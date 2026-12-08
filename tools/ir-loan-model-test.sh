#!/usr/bin/env bash
# The loan model (tools/ir-loan-model.pl) must agree with the production
# ownership checker on every probe, and each ablated model rule must
# disagree somewhere: the probes have teeth. Dynamic disjoint loans, pair
# transport and affine array slots are judged the same way when COMPILER
# admits them; until then their fixtures must keep their pinned refusal, so
# the integration that admits them has to switch these rows on here.
set -euo pipefail
[[ $# == 1 ]] || { echo "usage: $0 COMPILER" >&2; exit 2; }
compiler=$(realpath "$1")
cd "$(dirname "$0")/.."
mkdir -p target
work=$(mktemp -d "$PWD/target/ir-loan-model.XXXXXX")
trap 'rm -rf "$work"' EXIT
fixtures=tools/fixtures/ir-effects

model() { perl "${model_script:-tools/ir-loan-model.pl}" tools/ir-effects.table "$compiler" "$work" "$@"; }
lower() { (cd "$fixtures" && "$compiler" ir "$1.lkj" --no-store -o "$work/$1.lkjir") 2> "$work/$1.err"; }
runs() {
    local engine
    for engine in native interpreter; do
        [[ $("$compiler" run "$1" --no-store --engine "$engine") == "$2" ]] || { echo "$1 $engine did not print $2" >&2; exit 1; }
    done
}

# Each ablation removes one model rule; the checker must then disagree.
ablation() {
    local name=$1 expression=$2 ir=$3
    model_script="$work/ablation-$name.pl"
    sed "$expression" tools/ir-loan-model.pl > "$model_script"
    cmp -s "$model_script" tools/ir-loan-model.pl && { echo "ablation $name did not change the model" >&2; exit 1; }
    if model "$ir" > "$work/ablation.out" 2> "$work/ablation.err"; then
        echo "ablation $name still agrees with the checker" >&2; exit 1
    fi
    echo "model control $name: refused ($(grep -c 'model' "$work/ablation.err") disagreements)"
    unset model_script
}

# Source mutants: each must be refused with CODE at check, or trap at run.
mutant() {
    local name=$1 fixture=$2 expression=$3 code=$4
    perl -0pe "$expression" "$fixtures/$fixture.lkj" > "$work/$name.lkj"
    cmp -s "$work/$name.lkj" "$fixtures/$fixture.lkj" && { echo "mutant $name did not change $fixture" >&2; exit 1; }
    if [[ $code == R* ]]; then
        local engine
        for engine in native interpreter; do
            if "$compiler" run "$work/$name.lkj" --no-store --engine "$engine" > /dev/null 2> "$work/$name.err"; then
                echo "mutant $name ran on $engine" >&2; exit 1
            fi
            grep -q " $code " "$work/$name.err" || { echo "mutant $name trapped without $code on $engine" >&2; cat "$work/$name.err" >&2; exit 1; }
        done
    else
        if "$compiler" check "$work/$name.lkj" --no-store > /dev/null 2> "$work/$name.err"; then
            echo "mutant $name escaped the checker" >&2; exit 1
        fi
        head -1 "$work/$name.err" | grep -q ": $code " || { echo "mutant $name refused without $code" >&2; cat "$work/$name.err" >&2; exit 1; }
    fi
    echo "mutant $name: $code"
}

# Base loans: field splits, dynamic indices, shared/exclusive and deref chains.
lower loans
"$compiler" check "$work/loans.lkjir" --no-store
runs "$fixtures/loans.lkj" 33
model "$work/loans.lkjir"
ablation holder-scope 's/my \$end = \$l->{ends}{\$h} \/\/ \$#ins + 1;/my $end = $l->{holders}{$h} + 1;/' "$work/loans.lkjir"
ablation deref-chain 's/\$last\[\$li\] = \$last\[\$lj\] if defined \$h/$last[$li] = $last[$lj] if 0 \&\& defined $h/' "$work/loans.lkjir"
ablation reference-crossing "s/\\\$crosses = 1 if \\\$types\\[\\\$t\\]\\[0\\] eq 'ref';/\\\$crosses = 0;/" "$work/loans.lkjir"
ablation shared-shared "s/(\\\$mode eq 'mut' || \\\$loans\\[\\\$li\\]{mode} eq 'mut')/1/" "$work/loans.lkjir"
ablation field-split "s/return 0 if \\\$x->\\[0\\] eq 'field' && \\\$y->\\[0\\] eq 'field' && \\\$x->\\[1\\] != \\\$y->\\[1\\];/return 1 if \\\$x->[0] eq 'field' \\&\\& \\\$y->[0] eq 'field' \\&\\& \\\$x->[1] != \\\$y->[1];/" "$work/loans.lkjir"
ablation dynamic-index "s/        return 1 if \\\$x->\\[0\\] ne \\\$y->\\[0\\];/        return 0 if \\\$x->[0] eq 'index';\\n        return 1 if \\\$x->[0] ne \\\$y->[0];/" "$work/loans.lkjir"

pending=()
# Dynamic disjoint loans and pair transport.
if lower disjoint; then
    "$compiler" check "$work/disjoint.lkjir" --no-store
    runs "$fixtures/disjoint.lkj" 72
    model "$work/disjoint.lkjir"
    ablation pair-carries "s/unless (\\\$m =~ \\/\\^(borrow|slice-borrow|view-range)\\\$\\/)/unless (\\\$m =~ \\/^(borrow|slice-borrow|view-range|intrinsic|call)\\\$\\/)/" "$work/disjoint.lkjir"
    mutant disjoint-overlap disjoint 's/(\*a = \*a \+ 1;)/let c = &mut owner[0];\n    *c = 1;\n    $1/' E_BORROW
    mutant disjoint-owner-move disjoint 's/(\*b = \*b \+ 2;)/let moved = owner;\n    $1/' E_BORROW
    mutant disjoint-equal disjoint 's/direct\(0, 2\)/direct(1, 1)/' R0003
    mutant transport-index-split disjoint 's/values\.disjoint_mut\(i, j\)/(&mut values[i], &mut values[j])/' E_BORROW
    mutant transport-duplicate-leaf disjoint 's/    values\.disjoint_mut\(i, j\)\n/    let (a, _b) = values.disjoint_mut(i, j);\n    (a, a)\n/' E_BORROW
    mutant transport-caller-owner disjoint 's/(    \*a = total;)/    owner[1] = 0;\n$1/' E_BORROW
    mutant transport-wrong-input disjoint "s/fn split<'a>\\(values: &'a mut \\[u64\\], i: usize, j: usize\\) -> \\(&'a mut u64, &'a mut u64\\)/fn split<'a, 'b>(values: &'a mut [u64], other: &'b mut u64, i: usize, j: usize) -> (&'b mut u64, &'b mut u64)/; s/split\\(&mut owner, i, j\\)/split(&mut owner, &mut spare, i, j)/; s/(    let mut owner = \\[1u64)/    let mut spare = 0u64;\\n\$1/" E_BORROW
elif grep -Eq 'disjoint\.lkj:4:5: E_UNSUPPORTED method disjoint_mut|disjoint\.lkj:17:18: E_BORROW view contains aliasing mutable references' "$work/disjoint.err"; then
    pending+=("disjoint/transport ($(head -1 "$work/disjoint.err" | grep -o 'E_[A-Z]*'))")
else
    echo "disjoint.lkj changed its refusal:" >&2; cat "$work/disjoint.err" >&2; exit 1
fi

# Affine fixed-array slots.
if lower slots; then
    "$compiler" check "$work/slots.lkjir" --no-store
    runs "$fixtures/slots.lkj" 70
    model "$work/slots.lkjir"
    ablation slot-moves 's/push @slot_events, \[\$k, \$place\[0\], \$place\[2\], 1, \$d->{def}{dst}\]/push @slot_events, [$k, $place[0], $place[2], 0, $d->{def}{dst}]/' "$work/slots.lkjir"
    ablation exact-slot "s/my \\\$want = \\\$j == \\\$len ? 'E_TYPE' : \\\$vacant{\\\$j} ? 'ok' : 'E_IR';/my \\\$want = \\\$j == \\\$len ? 'E_TYPE' : 'E_IR';/" "$work/slots.lkjir"
    ablation slot-bounds "s/my \\\$want = \\\$j == \\\$len ? 'E_TYPE' : \\\$vacant{\\\$j} ? 'E_MOVE'/my \\\$want = \\\$j == \\\$len ? 'ok' : \\\$vacant{\\\$j} ? 'E_MOVE'/" "$work/slots.lkjir"
    mutant slot-reuse slots 's/take\(c\) \+ take\(a\) \+ take\(b\)/take(c) + take(a) + take(b) + take(arr[0])/' E_BORROW
    mutant slot-field slots 's/take\(last\) \* 10/arr[0].id + take(last) * 10/' E_MOVE
    mutant slot-whole slots 's/take\(last\) \* 10 \+ take\(first\)/{ let whole = &arr; take(last) * 10 + take(first) + whole.len() as u64 }/' E_MOVE
elif grep -q 'slots\.lkj:8:1: E_BORROW cannot move out of a borrow or indexed collection' "$work/slots.err"; then
    pending+=("array slots (E_BORROW)")
else
    echo "slots.lkj changed its refusal:" >&2; cat "$work/slots.err" >&2; exit 1
fi

if (( ${#pending[@]} )); then
    printf 'pending integration, refusal pinned: %s\n' "${pending[@]}"
fi
echo "ok ir-loan model: checker agrees on every probe, ablations and mutants refused"
