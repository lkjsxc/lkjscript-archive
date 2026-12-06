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
