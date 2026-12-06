#!/usr/bin/env bash
# D5: ordinary cleanup does not discharge a protocol obligation.
set -euo pipefail
cd "$(dirname "$0")/.."
compiler=$(realpath "${1:-target/lkjscript}")
fixtures=$PWD/tests/fixtures/cancel-delivery
mkdir -p target
work=$(mktemp -d "$PWD/target/cancel-delivery.XXXXXX")
# Keep the evidence on failure for diagnosis; the caller owns retained evidence.
trap 'c=$?; if ((c)); then printf "cancel-delivery evidence: %s\n" "$work" >&2; else rm -rf "$work"; fi' EXIT
record() {
    local label=$1 code=0
    shift
    "$@" > "$work/$label.out" 2> "$work/$label.err" || code=$?
    printf '%s\n' "$code" > "$work/$label.exit"
}
accept() {
    local label=$1
    shift
    record "$label" "$@"
    [[ $(cat "$work/$label.exit") == 0 && ! -s "$work/$label.err" ]]
}
refuse() {
    local label=$1 expected=$2
    shift 2
    record "$label" "$@"
    [[ $(cat "$work/$label.exit") != 0 && ! -s "$work/$label.out" ]]
    grep -Fq 'E_OBLIGATION' "$work/$label.err"
    grep -Fq "$expected" "$work/$label.err"
    cat "$work/$label.err"
}
both() {
    local label=$1 file=$2
    for engine in native interpreter; do
        record "$label-$engine" "$compiler" run "$file" --engine "$engine" --no-store
    done
    for suffix in out err exit; do cmp "$work/$label-native.$suffix" "$work/$label-interpreter.$suffix"; done
}
cat > "$work/good.expected" <<'EXPECTED'
request=41 done=true r1=true r2=true trace=AB eof=true
request=41 done=false r1=false r2=false trace=AR eof=true
EXPECTED
cat > "$work/bad.expected" <<'EXPECTED'
request=41 done=true r1=true r2=true trace=AB eof=true
request=41 done=false r1=true r2=false trace=A eof=true
EXPECTED
accept source-check "$compiler" check "$fixtures/delivery.lkj" --no-store
both source "$fixtures/delivery.lkj"
[[ $(cat "$work/source-native.exit") == 0 && ! -s "$work/source-native.err" ]]
cmp "$work/source-native.out" "$work/good.expected"
cat "$work/source-native.out"
accept ir "$compiler" ir "$fixtures/delivery.lkj" --no-store -o "$work/good.lkjir"
grep -Fq 'type "Pending" struct consume "request"' "$work/good.lkjir"
accept raw-check "$compiler" check "$work/good.lkjir" --no-store
both raw "$work/good.lkjir"
[[ $(cat "$work/raw-native.exit") == 0 && ! -s "$work/raw-native.err" ]]
cmp "$work/raw-native.out" "$work/good.expected"
for p in missing_rollback early_return; do
    refuse "$p" 'live must-consume obligation' "$compiler" check "$fixtures/$p.lkj" --no-store
done
# An untrusted text producer must not bypass the flag by using ordinary drop.
sed '/^#\[must_consume\]$/d' "$fixtures/missing_rollback.lkj" > "$work/unmarked.lkj"
accept unmarked-ir "$compiler" ir "$work/unmarked.lkj" --no-store -o "$work/unmarked.lkjir"
sed 's/type "Pending" struct move/type "Pending" struct consume/' "$work/unmarked.lkjir" > "$work/forged-drop.lkjir"
refuse raw-drop 'live must-consume obligation' "$compiler" check "$work/forged-drop.lkjir" --no-store
# A handler can intentionally consume the token and still omit rollback.
# This is the behavioral law that neither linearity mechanism proves.
sed 's/r1.rollback(\*request);/drop(request);/' "$fixtures/delivery.lkj" > "$work/false-handler.lkj"
accept false-handler-check "$compiler" check "$work/false-handler.lkj" --no-store
both false-handler "$work/false-handler.lkj"
[[ $(cat "$work/false-handler-native.exit") == 0 && ! -s "$work/false-handler-native.err" ]]
cmp "$work/false-handler-native.out" "$work/bad.expected"
cat "$work/false-handler-native.out"
# Traps bypass cleanup; normal-return obligations do not promise unwind.
accept trap-check "$compiler" check "$fixtures/trap.lkj" --no-store
both trap "$fixtures/trap.lkj"
[[ $(cat "$work/trap-native.exit") == 1 ]]
printf 'A before trap\n' > "$work/trap.expected"
cmp "$work/trap-native.out" "$work/trap.expected"
grep -Fq 'R0016 trap at cancellation cut' "$work/trap-native.err"
cat "$work/trap-native.out" "$work/trap-native.err"
cat > "$work/nested.lkj" <<'SOURCE'
#[must_consume]
struct Pending { request: Box<i64> }
fn main() {
    let pending = Pending { request: Box::new(41i64) };
    let nested = Box::new(pending);
    drop(nested);
}
SOURCE
refuse nested 'must-consume type cannot be nested or borrowed' "$compiler" check "$work/nested.lkj" --no-store
cat > "$work/copy-payload.lkj" <<'SOURCE'
#[must_consume]
struct Pending { request: i64 }
fn main() { let pending = Pending { request: 41i64 }; drop(pending); }
SOURCE
refuse copy-payload 'must-consume requires one affine field' "$compiler" check "$work/copy-payload.lkj" --no-store
# Authenticated interface, including binary serialization and a warm reuse.
mkdir -p "$work/units/store" "$work/key"
unit_root=$work/units
unit_key=$(XDG_STATE_HOME="$work/key" sh tools/store-key.sh)
cat > "$unit_root/units.lkj" <<'SOURCE'
const UNITS: &[&str] = &["provider=provider.lkj", "app=app.lkj"];
const DEPENDS: &[&str] = &["app=provider"];
const ENTRY: &str = "app::main";
SOURCE
cat > "$unit_root/provider.lkj" <<'SOURCE'
#[must_consume]
pub struct Pending { request: Box<i64> }
pub fn issue(request: i64) -> Pending { Pending { request: Box::new(request) } }
pub fn settle(pending: Pending) -> i64 { let request = pending.request; *request }
SOURCE
cat > "$unit_root/app.lkj" <<'SOURCE'
pub fn main() -> i64 {
    let pending = crate::provider::issue(41i64);
    crate::provider::settle(pending)
}
SOURCE
unit_opts=(units.lkj --source-dir "$unit_root" --store "$unit_root/store" --store-key "$unit_key" --stats)
record units-cold "$compiler" check-units "${unit_opts[@]}"
[[ $(cat "$work/units-cold.exit") == 0 ]]
record units-warm "$compiler" check-units "${unit_opts[@]}"
[[ $(cat "$work/units-warm.exit") == 0 ]]
grep -Fq 'checked=0 reused=2' "$work/units-warm.out"
sed -i 's/crate::provider::settle(pending)/drop(pending); 41i64/' "$unit_root/app.lkj"
refuse unit-drop 'live must-consume obligation' "$compiler" check-units "${unit_opts[@]}"
printf 'ok D5 must-consume: source/raw IR, both engines, early return, trap, forged handler limit, unit reuse\n'
