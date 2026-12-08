#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
compiler=$(realpath "${1:-target/lkjscript}")
fixtures=formal/examples/import-law/witness
counter=formal/examples/import-law/transition
mkdir -p target
tmp=$(mktemp -d "$PWD/target/witness-law.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
evidence=${2:-"$tmp/evidence"}
mkdir "$evidence"
key=$(XDG_STATE_HOME="$tmp/state" sh tools/store-key.sh)

build() {
    label=$1
    log="$evidence/$label.log"
    start=$(date +%s%N)
    status=0
    "$compiler" build-units units.lkj --source-dir "$src" --store "$2" \
        --store-key "$key" --grant output -o "$image" --stats >"$log" 2>&1 || status=$?
    end=$(date +%s%N)
    printf '%s exit=%s wall_ms=%s\n' "$label" "$status" "$(((end - start) / 1000000))"
    awk '/^LKJSCRIPT_UNIT_DETAIL / { print $2, $3 } /^LKJSCRIPT_UNITS / || /E_UNIT_LAW/ { print }' "$log"
    return "$status"
}

accept() {
    build "$@" || { cat "$log"; exit 1; }
}

refuse() {
    if build "$1" "$2"; then
        printf 'unexpected publication (%s)\n' "$1" >&2
        exit 1
    fi
    grep -Fq "E_UNIT_LAW $3" "$log" || { cat "$log"; exit 1; }
    cmp "$previous" "$image"
    printf '%s preserved image %s\n' "$1" "$(sha256sum "$image" | cut -d ' ' -f 1)"
}

disposition() {
    grep -Fq "LKJSCRIPT_UNIT_DETAIL name=$1 disposition=$2 " "$log" || { cat "$log"; exit 1; }
}

unit_identity() {
    identity=$(sed -n "s/^LKJSCRIPT_UNIT_DETAIL name=$1 .* $2=\([0-9a-f]*\) .*/\1/p" "$log")
    test "${#identity}" -eq 64 || { cat "$log" >&2; exit 1; }
    printf '%s\n' "$identity"
}

src="$tmp/probe-src"
image="$tmp/counter-image"
previous="$tmp/counter-previous"
mkdir "$src" "$tmp/local-store" "$tmp/import-store" "$tmp/enum-store"
cp "$counter/counter.lkj" "$fixtures/scalar.lkj" "$src/"
sed -e 's/\["counter=counter.lkj", /["counter=counter.lkj", "scalar=scalar.lkj", /' \
    -e 's/\["client=counter"\]/["client=counter", "client=scalar"]/' \
    "$counter/units.lkj" >"$src/units.lkj"
sed -e 's/{ seed as i64 }/{ identity(seed) }/' \
    -e '/    let mut first =/i\    assert_eq!(initial(42u8), 42i64);' \
    "$counter/client.lkj" >"$tmp/scalar-client.lkj"
cat "$fixtures/scalar.lkj" "$tmp/scalar-client.lkj" >"$src/client.lkj"
accept local-scalar-cold "$tmp/local-store"
disposition client checked
grep -Fq '"unit_transition_valid_states":512' "$log"
cp "$image" "$previous"
accept local-scalar-warm "$tmp/local-store"
grep -Fq 'checked=0 reused=3 emitted=0' "$log"
grep -Fq '"unit_transition_valid_states":512' "$log"
cmp "$previous" "$image"
printf '1\n' >"$tmp/counter.expected"
"$image" >"$tmp/counter.actual"
cmp "$tmp/counter.expected" "$tmp/counter.actual"

printf 'use crate::scalar::identity;\n' >"$src/client.lkj"
cat "$tmp/scalar-client.lkj" >>"$src/client.lkj"
refuse imported-scalar-cold "$tmp/import-store" 'unsupported finite call closure at scalar::identity'
disposition client checked
refuse imported-scalar-warm "$tmp/import-store" 'unsupported finite call closure at scalar::identity'
disposition client reused

sed '/^pub fn initial/d' "$tmp/scalar-client.lkj" >"$src/client.lkj"
cat "$fixtures/local-enum.lkj" >>"$src/client.lkj"
refuse local-enum-cold "$tmp/enum-store" 'unsupported finite call closure at client::initial'
disposition client checked
refuse local-enum-warm "$tmp/enum-store" 'unsupported finite call closure at client::initial'
disposition client reused
printf '%s\n' 'pub mod client; pub mod counter; pub mod scalar;' \
    'fn main(output: Stdout) { client::main(output); }' >"$src/main.lkj"
"$compiler" ir main.lkj --source-dir "$src" --no-store -o "$evidence/local-enum.lkjir"

src="$tmp/order-src"
image="$tmp/order-image"
previous="$tmp/order-previous"
mkdir "$src" "$tmp/warm-order-store" "$tmp/cold-lawful-store" "$tmp/cold-cyclic-store"
cp "$counter/counter.lkj" "$fixtures/client.lkj" "$fixtures/witness.lkj" "$src/"
sed '/TRANSITION_LAW/d' "$fixtures/units.lkj" >"$src/units.lkj"
printf '%s\n' 'pub mod client; pub mod counter; pub mod witness;' \
    'fn main(output: Stdout) { client::main(output); }' >"$src/main.lkj"
printf '%s\n' 'pub mod client; pub mod counter; pub mod witness;' \
    'fn main() -> i64 { client::initial(5u8) }' >"$src/model.lkj"

oracle() {
    for engine in native interpreter; do
        "$compiler" run main.lkj --source-dir "$src" --engine "$engine" --no-store --grant output \
            >"$evidence/$1-$engine.out"
        cmp "$evidence/$1.expected" "$evidence/$1-$engine.out"
    done
    cat "$evidence/$1-native.out"
}

printf '%s\n' 'pairs 9 failed 0 triples 27 failed 0' >"$evidence/lawful.expected"
oracle lawful
"$compiler" ir model.lkj --source-dir "$src" --no-store -o "$evidence/order-model.lkjir"
accept lawful-without-claim "$tmp/warm-order-store"
lawful_interface=$(unit_identity witness interface)
lawful_projection=$(unit_identity witness projection)
lawful_body=$(unit_identity witness body)
"$image" >"$evidence/lawful-linked.out"
cmp "$evidence/lawful.expected" "$evidence/lawful-linked.out"
cp "$image" "$previous"

cp "$fixtures/units.lkj" "$src/units.lkj"
closure='unsupported finite call closure at client::triple_holds'
refuse lawful-cold "$tmp/cold-lawful-store" "$closure"
disposition client checked
refuse lawful-warm "$tmp/warm-order-store" "$closure"
disposition client reused
disposition witness reused

# Flip A/C in compare. Keep the line count so the projected client input is exact.
sed 's/difference == 2i64/difference == -2i64/' "$fixtures/witness.lkj" >"$src/witness.lkj"
printf '%s\n' 'triple 0 1 2' 'triple 1 2 0' 'triple 2 0 1' \
    'pairs 9 failed 0 triples 27 failed 3' >"$evidence/cyclic.expected"
oracle cyclic
refuse cyclic-warm-swap "$tmp/warm-order-store" "$closure"
disposition client reused
disposition witness checked
test "$(unit_identity witness interface)" = "$lawful_interface"
test "$(unit_identity witness projection)" = "$lawful_projection"
test "$(unit_identity witness body)" != "$lawful_body"
refuse cyclic-warm-repeat "$tmp/warm-order-store" "$closure"
disposition client reused
disposition witness reused
refuse cyclic-cold "$tmp/cold-cyclic-store" "$closure"
disposition client checked
sed '/TRANSITION_LAW/d' "$fixtures/units.lkj" >"$src/units.lkj"
image="$tmp/cyclic-image"
accept cyclic-without-claim "$tmp/warm-order-store"
"$image" >"$evidence/cyclic-linked.out"
cmp "$evidence/cyclic.expected" "$evidence/cyclic-linked.out"
printf 'ok finite witness-law controls and publication boundary\n'
