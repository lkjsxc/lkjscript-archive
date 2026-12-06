#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
compiler=${LKJSCRIPT_BINARY:-target/lkjscript}
mkdir -p target
work=$(mktemp -d "$PWD/target/sealed-unit-ir.XXXXXX")
trap 'rm -rf "$work"' EXIT
"$compiler" build src/sealed_units_main.lkj --source-dir . --library-dir library \
    --runtime-source library/runtime.lkj -o "$work/controls"
while read -r provider client expected; do
    case "$provider" in ''|'#'*) continue ;; esac
    "$work/controls" "$provider" "$client" "$expected"
done < tests/fixtures/sealed-units/cases.tsv

fixtures=tests/fixtures/sealed-units
pair() {
    provider="$fixtures/$1.lkjir"
    client="$fixtures/$2.lkjir"
    "$compiler" check "$client" --unit-provider "$provider"
    test "$("$compiler" run "$client" --unit-provider "$provider" --engine interpreter)" = 42
}
pair even honest
pair obligation honest_discharge
refused() {
    provider="$fixtures/$1.lkjir"
    client="$fixtures/$2.lkjir"
    physical=$(awk -v row="$3" '$0 ~ ("^@" row " ") { print NR; exit }' "$client")
    test -n "$physical"
    if "$compiler" check "$client" --unit-provider "$provider" > "$work/diagnostic" 2>&1; then exit 1; fi
    grep -F "$client:$physical:1: E_SEAL" "$work/diagnostic"
    if "$compiler" run "$client" --unit-provider "$provider" --engine interpreter --unchecked-ir > "$work/diagnostic" 2>&1; then exit 1; fi
    grep -F "$client:$physical: M_SEAL" "$work/diagnostic"
}
refused even foreign_construct 12:11
refused obligation foreign_extract 21:2
