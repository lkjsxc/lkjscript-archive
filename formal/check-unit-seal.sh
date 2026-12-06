#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean=${LEAN:-lean}
case "$("$lean" --version)" in
    'Lean (version 4.19.0,'*) ;;
    *) echo 'expected Lean 4.19.0' >&2; exit 1 ;;
esac
mkdir -p target
tmp=$(mktemp -d "$PWD/target/unit-seal.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
fixtures=tests/fixtures/sealed-units

compile() {
    local m=$1 path=$2
    "$lean" -DwarningAsError=true -o "$tmp/$m.olean" "$path" | tee "$tmp/$m.log"
    awk '/depends on axioms:/ {
        sub(/^.*depends on axioms: /,"")
        gsub(/\[|\]|,/, " ")
        for (i=1; i<=NF; ++i) if ($i != "propext" && $i != "Quot.sound") exit 1
    }' "$tmp/$m.log"
}

for m in Scalar Native Input UnitSeal UnitSealRows; do compile "$m" "formal/$m.lean"; done

quote() {
    "$lean" --run formal/QuoteIR.lean "$fixtures/$1.lkjir" "$tmp/$2.lean" UnitSealRows "$2"
    compile "$2" "$tmp/$2.lean"
}

quote even EvenOwner
quote honest Honest
quote foreign_construct Foreign
quote obligation Delivery
quote honest_discharge Discharge
quote foreign_extract Extract

quote vault Vault
quote choices Choices
quote nested_read NestedRead
quote nested_borrow NestedBorrow
quote nested_whole NestedWhole
quote nested_image NestedImage
quote bound_owner BoundOwner
quote bound_client BoundClient
quote dyn_owner DynOwner
quote dyn_client DynClient
quote choice_owner ChoiceOwner
quote choice_tag ChoiceTag
quote choice_construct ChoiceBuild
quote choice_test ChoiceTest
quote choice_intrinsic ChoiceIntrinsic

compile UnitSealControls formal/UnitSealControls.lean
echo 'Unit seals: linked access theorem and decoded two-unit controls checked'
