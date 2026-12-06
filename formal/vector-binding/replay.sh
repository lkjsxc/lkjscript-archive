#!/usr/bin/env bash
# External formal experiment; no production change or shared gate.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
stack=$root/target/stack
compiler=$stack/target/lkjscript
out=$root/target/vector-binding
lean=${LEAN:-lean}
export LKJSCRIPT_GATE_JOBS=4
export LEAN_PATH=$out/lean
mkdir -p "$LEAN_PATH"
test "$(git -C "$stack" rev-parse HEAD)" = be4fe391788a97a34fdd28a30cd2a9dd65ee89e2
test -z "$(git -C "$stack" status --short)"
test -x "$compiler"
case "$("$lean" --version)" in "Lean (version 4.19.0,"*) ;; *) exit 1;; esac
rm -f "$out/verified"
printf 'case\tseconds\tpeak_rss_kib\n' > "$out/replay.tsv"
timed() {
    local name=$1; shift
    /usr/bin/time -a -o "$out/replay.tsv" -f "$name\t%e\t%M" "$@"
}
# The formal6 correspondence guards, on the actual detached D3 stack.
runtime=$stack/library/runtime.lkj
awk '/^(pub )?fn (add_extent|payload_class|take_region|allocate|release)\(/ {p=1} p{print} p&&/^}$/ {p=0}' "$runtime" > "$out/helpers"
awk '/^    fn intrinsic_vec_push\(/ {p=1} p{print} p&&/^    }$/ {exit}' "$stack/src/native/intrinsics.lkj" > "$out/native-push"
awk '/^        TypeKind::Vec \{ inner \} \| TypeKind::Array \{ inner, \.\. \} => \{/ {p=1} p{print} p&&/^        }$/ {exit}' "$stack/src/native.lkj" > "$out/native-cleanup"
awk '/^            TypeKind::Vec \{ \.\. \} => \{/ {p=1} p{print} p&&/^            }$/ {exit}' "$stack/src/native/layout.lkj" > "$out/native-layout"
awk '/^    a.bind\(p.remap\);/ {p=1} p{print} p&&/^    a.ret\(\);$/ {exit}' "$stack/src/native/platform.lkj" > "$out/native-remap"
(cd "$out" && sha256sum -c <<'HASH'
9927e88ffcc9cc49a58233bb43c43057772438eeb57267daad383ceaad89defc  helpers
d6eed1386959a84a400d6c39e43a8bcb3b7ae0986e7151c09229beafd148227e  native-push
1f49ab16d432fed0a00e34ae4f315f7b440e1b4122cb35261b9a6fd55a1dda97  native-cleanup
77da153ccf81bb2024997395546a2f1e6447b17bb989529f77c81b7a3df81  native-layout
d32af0bda9da59782f20a18f5a1d910cca0892f3d1b536475360bee2532965f5  native-remap
HASH
)
sed 's/if bytes <= old_size {/if bytes <= old_size * 2 {/' "$runtime" > "$out/p7-runtime.lkj"
if [[ -n ${LKJSCRIPT_P7_RUNTIME:-} ]]; then
    cmp "$out/p7-runtime.lkj" "$LKJSCRIPT_P7_RUNTIME"
    echo 'P7 historical mutant: byte-identical'
fi
sed '/^pub fn reallocate(pointer: u64, bytes: u64) -> u64 {/a\    if pointer != 0 { return raw_fail(); }' "$runtime" > "$out/refuse-runtime.lkj"
# Quote the complete body and exact native emitter slices, as in formal6.
emit_text() {
    printf 'def %s : List String := [\n' "$1"
    awk '{ if ($0 ~ /["\\]/) exit 1; line=$0; sub(/^[[:space:]]*/, "", line); printf "  %c%s%c,\n",34,line,34 }' "$2"
    printf ']\n'
}
emit_runtime() {
    awk '/^pub fn reallocate\(/ {p=1;n++} p{print} p&&/^}$/ {p=0;closed++} END{if(n!=1 || closed!=1)exit 1}' "$2" > "$out/runtime-body"
    emit_text "$1" "$out/runtime-body"
}
{
    echo 'import VectorBinding'
    echo 'namespace VectorInputs'
    emit_runtime baseline "$runtime"
    emit_runtime p7Source "$out/p7-runtime.lkj"
    emit_runtime refusalSource "$out/refuse-runtime.lkj"
    emit_text nativePush "$out/native-push"
    emit_text nativeCleanup "$out/native-cleanup"
    emit_text nativeLayout "$out/native-layout"
    echo 'def text : AllocatorRefinement.NativeText := ⟨nativePush,nativeCleanup,nativeLayout⟩'
    echo 'end VectorInputs'
} > "$LEAN_PATH/VectorInputs.lean"

for name in base stale; do
    "$compiler" ir "formal/vector-binding/$name.lkj" --no-store -o "$out/$name.original.lkjir"
    "$compiler" build "$out/$name.original.lkjir" --entry probe --no-store --profile --profile-ir "$out/$name.selected.lkjir" -o "$out/$name.profile"
    "$compiler" check "$out/$name.selected.lkjir" --no-store
done
for name in p7 refuse; do
    "$compiler" build "$out/base.original.lkjir" --entry probe --no-store --profile --profile-ir "$out/$name.selected.lkjir" --runtime-source "$out/$name-runtime.lkj" -o "$out/$name.profile"
    cmp "$out/base.selected.lkjir" "$out/$name.selected.lkjir"
done
# Raw IR twin of the rejected source, with live shared projected reference
# held across the push and read afterwards. No admitted image is produced.
awk '
/^destructor 20 1$/ {print "type \"&t20\" ref shared 20"}
/^@5:28 intrinsic/ {print "local \"$\" 4 let\nlocal \"$\" 24 let\nlocal \"$\" 3 let"}
/^@9:9 borrow 15 mut 1$/ {print "@9:1 int 30 0\n@9:1 borrow 31 shared 1 index 30"}
{print}
/^@9:9 intrinsic 16 "vec_push" 15 14$/ {print "@9:1 read 32 copy 31 deref field 0\n@9:1 drop 32\n@9:1 drop 31\n@9:1 drop 30"}
' "$out/base.selected.lkjir" > "$out/loan.raw.lkjir"
if "$compiler" check "$out/loan.raw.lkjir" --no-store > "$out/loan.check.log" 2>&1; then
    echo "unexpected loan admission" >&2; exit 1
fi
grep -F E_BORROW "$out/loan.check.log"
run_case() {
    local name=$1 source=$2 engine=$3 expected_status=$4 expected_output=$5; shift 5
    local status=0
    "$compiler" run "$source" --entry probe --engine "$engine" --no-store "$@" > "$out/$name.$engine.stdout" 2> "$out/$name.$engine.stderr" || status=$?
    echo "$name $engine status=$status"
    cat "$out/$name.$engine.stdout" "$out/$name.$engine.stderr"
    test "$status" = "$expected_status"
    test "$(cat "$out/$name.$engine.stdout")" = "$expected_output"
}
{
    for e in native interpreter; do
        run_case base "$out/base.selected.lkjir" "$e" 0 45 --no-opt
        run_case stale "$out/stale.selected.lkjir" "$e" 0 45 --no-opt
        run_case p7 "$out/p7.selected.lkjir" "$e" 0 45 --no-opt --runtime-source "$out/p7-runtime.lkj"
        run_case loan-source formal/vector-binding/loan.lkj "$e" 1 ''
        grep -F 'E_BORROW' "$out/loan-source.$e.stderr"
        run_case loan-raw "$out/loan.raw.lkjir" "$e" 1 '' --no-opt
        grep -F 'E_BORROW' "$out/loan-raw.$e.stderr"
    done
    run_case refuse "$out/refuse.selected.lkjir" native 1 '' --no-opt --runtime-source "$out/refuse-runtime.lkj"
    grep -F 'R0006' "$out/refuse.native.stderr"
    run_case refuse "$out/refuse.selected.lkjir" interpreter 0 45 --no-opt --runtime-source "$out/refuse-runtime.lkj"
    # Exact historical P7 shape (Copy i64, a distinct experiment).
    for e in native interpreter; do
        run_case historical-good formal/vector-binding/p7-historical.lkj "$e" 0 2080 --runtime-source "$runtime"
    done
    run_case historical-p7 formal/vector-binding/p7-historical.lkj native 0 1662 --runtime-source "$out/p7-runtime.lkj"
    run_case historical-p7 formal/vector-binding/p7-historical.lkj interpreter 0 2080 --runtime-source "$out/p7-runtime.lkj"
} | tee "$out/engines.log"

{
for m in Scalar Native Input Bundle Calls CallInput CallRules PointFacts PointFrames BoundsFacts LendingFacts Lending PointRead PointBinding MovingVec MovingVecPerm AllocatorRefinement AllocatorPhysical AllocatorNative AllocatorSource AllocatorNativeSource VectorPoint VectorFlow VectorBinding; do
    timed "$m" "$lean" -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "formal/$m.lean"
done
quote() {
    local name=$1 path=$2
    "$lean" --run formal/QuoteIR.lean "$path" "$LEAN_PATH/$name.lean" Init
    sed -i "/^def rows/i namespace $name" "$LEAN_PATH/$name.lean"
    printf 'end %s\n' "$name" >> "$LEAN_PATH/$name.lean"
    timed "$name" "$lean" -DwarningAsError=true -o "$LEAN_PATH/$name.olean" "$LEAN_PATH/$name.lean"
}
quote BaseIR "$out/base.selected.lkjir"
quote StaleIR "$out/stale.selected.lkjir"
quote LoanIR "$out/loan.raw.lkjir"
timed VectorInputs "$lean" -DwarningAsError=true -o "$LEAN_PATH/VectorInputs.olean" "$LEAN_PATH/VectorInputs.lean"
timed VectorControls "$lean" -DwarningAsError=true -o "$LEAN_PATH/VectorControls.olean" formal/VectorControls.lean
} | tee "$out/lean.log"
# Refuse accidental use of sorryAx, native_decide, Classical.choice, etc.
awk '/depends on axioms:/ && /Lkj.Vector(Point|Binding)\./ {
    n++; sub(/^.*depends on axioms: \[/,""); sub(/\]$/,"");
    count=split($0,a,", ");
    for (i=1;i<=count;i++) if (a[i]!="propext" && a[i]!="Quot.sound") { print "Unexpected axiom: " a[i] > "/dev/stderr"; bad=1 }
} END { if (n<10 || bad) exit 1 }' "$out/lean.log"
wc -l -c formal/Vector*.lean
wc -c "$LEAN_PATH"/Vector*.olean
wc -c "$LEAN_PATH"/*.olean | tail -1
echo 'verified' > "$out/verified"
