#!/usr/bin/env bash
# Source emission, ordinary manifest admission, exact reuse, and a changed by-value ABI.
set -euo pipefail
cd "$(dirname "$0")/.."
compiler=$(realpath "${1:-target/lkjscript}")
mkdir -p target
work=$(mktemp -d "$PWD/target/sealed-source.XXXXXX")
trap 'rm -rf "$work"' EXIT
umask 077
mkdir "$work/src" "$work/store" "$work/fresh"
head -c 32 /dev/urandom > "$work/key"
cat > "$work/src/types.lkj" <<'LKJ'
pub struct Private { value: i64 }
pub struct Mixed { pub value: i64, word: i64 }
pub struct Empty;
pub struct Wrap<T> { value: T }
#[sealed] pub enum Hidden { Ready(i64), Gone }
#[sealed] pub struct Explicit { pub value: i64 }
#[must_consume] pub struct Pending { payload: Vec<i64> }
pub fn probe() -> i64 {
    let x = Wrap { value: 42i64 };
    x.value
}
LKJ
"$compiler" ir types.lkj --source-dir "$work/src" --library-dir library -o "$work/types.lkjir"
grep -Eq '^type "Private" struct sealed move' "$work/types.lkjir"
grep -Eq '^type "Explicit" struct sealed move' "$work/types.lkjir"
grep -Eq '^type "Hidden" enum sealed move' "$work/types.lkjir"
grep -Eq '^type "Pending" struct consume' "$work/types.lkjir"
grep -Eq '^type "Mixed" struct move' "$work/types.lkjir"
grep -Eq '^type "Empty" struct move' "$work/types.lkjir"
grep -Eq '^type "Wrap[^"]*" struct move' "$work/types.lkjir"
for kind in struct enum; do
    if [[ $kind == struct ]]; then decl='struct Item<T> { value: T }'; else decl='enum Item<T> { Full(T) }'; fi
    printf '#[sealed] pub %s\npub fn main() {}\n' "$decl" > "$work/src/generic.lkj"
    if "$compiler" check generic.lkj --source-dir "$work/src" --library-dir library > "$work/generic.log" 2>&1; then exit 1; fi
    grep -q 'E_SEAL' "$work/generic.log"
done

cat > "$work/src/units.lkj" <<'LKJ'
const UNITS: &[&str] = &["even=even.lkj", "app=app.lkj"];
const DEPENDS: &[&str] = &["app=even"];
const ENTRY: &str = "app::main";
LKJ
cat > "$work/src/even.lkj" <<'LKJ'
pub struct Even { value: i64 }
pub fn make(value: i64) -> Option<Even> {
    if value % 2 == 0 { Some(Even { value }) } else { None }
}
pub fn half(e: &Even) -> i64 { e.value / 2 }
pub fn value(e: &Even) -> i64 { e.value }
LKJ
cat > "$work/src/app.lkj" <<'LKJ'
use crate::even::{Even, half, make, value};
fn pass(e: Even) -> Even { e }
pub fn main() -> i64 {
    match make(84i64) {
        Some(e) => { let e = pass(e); half(&e) * 2 - value(&e) + 42 }
        None => 0,
    }
}
LKJ
run() {
    local phase=$1 store=$2
    "$compiler" build-units units.lkj --source-dir "$work/src" --library-dir library \
        --store "$store" --store-key "$work/key" -o "$work/image" --stats > "$work/$phase.log" 2>&1 || { cat "$work/$phase.log" >&2; return 1; }
    [[ $("$work/image") == 42 ]]
    printf '%s ' "$phase"
    grep '^LKJSCRIPT_UNITS ' "$work/$phase.log"
}
run cold "$work/store"
run unchanged "$work/store"
grep -q '^LKJSCRIPT_UNITS checked=0 reused=2 emitted=0 total=2' "$work/unchanged.log"
# P3: replace the stored even value with its half, keeping the ABI and client.
cat > "$work/src/even.lkj" <<'LKJ'
pub struct Even { half: i64 }
pub fn make(value: i64) -> Option<Even> {
    if value % 2 == 0 { Some(Even { half: value / 2 }) } else { None }
}
pub fn half(e: &Even) -> i64 { e.half }
pub fn value(e: &Even) -> i64 { e.half * 2 }
LKJ
run same-layout "$work/store"
# R2-P13: the second word changes the client's by-value argument/result ABI.
sed -i 's/struct Even { half: i64 }/struct Even { half: i64, spare: i64 }/;s/Even { half: value \/ 2 }/Even { half: value \/ 2, spare: 0i64 }/' "$work/src/even.lkj"
run changed-layout "$work/store"
run changed-layout-cold "$work/fresh"
grep -q '^LKJSCRIPT_UNITS checked=2 reused=0 emitted=2 total=2' "$work/changed-layout-cold.log"
echo 'ok sealed unit source and native layouts'
