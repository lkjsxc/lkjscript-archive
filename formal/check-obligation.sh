#!/usr/bin/env bash
# Bind the first-order obligation proof to the emitted delivery and fault rows.
set -euo pipefail
cd "$(dirname "$0")/.."
lean=${LEAN:-lean}
compiler=${LKJSCRIPT_COMPILER:-target/lkjscript}
case "$("$lean" --version)" in
    'Lean (version 4.19.0,'*) ;;
    *) echo 'expected Lean 4.19.0' >&2; exit 1 ;;
esac
mkdir -p target
tmp=$(mktemp -d "$PWD/target/obligation.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
fixtures=tests/fixtures/cancel-delivery

compile() {
    local name=$1 path=$2
    "$lean" -DwarningAsError=true -o "$tmp/$name.olean" "$path" | tee "$tmp/$name.log"
    awk '/depends on axioms:/ {
        sub(/^.*depends on axioms: /,"")
        gsub(/\[|\]|,/, " ")
        for (i=1; i<=NF; ++i) if ($i != "propext" && $i != "Quot.sound") exit 1
    }' "$tmp/$name.log"
}

for module in Obligation ObligationFacts DeliveryRows; do
    compile "$module" "formal/$module.lean"
done

"$compiler" ir "$fixtures/delivery.lkj" --no-store -o "$tmp/Good.lkjir"
# Ordinary affine lowering yields the same fault rows without admitting an
# invalid marked source. Keep the source locations by replacing one line.
for pair in 'missing_rollback Missing' 'early_return Early'; do
    read -r src name <<<"$pair"
    sed 's/^#\[must_consume\]$/\/\/ unmarked for raw producer/' "$fixtures/$src.lkj" > "$tmp/$src.lkj"
    "$compiler" ir "$tmp/$src.lkj" --no-store -o "$tmp/$name-unmarked.lkjir"
    sed 's/type "Pending" struct move/type "Pending" struct consume/' "$tmp/$name-unmarked.lkjir" > "$tmp/$name.lkjir"
done
# Forge a direct projected drop, and separately leave the whole moved local
# in the frame until Return. They exercise different guards.
sed 's/^@29:19 read 2 move 0 field 0$/@29:19 drop 0 field 0/' "$tmp/Good.lkjir" > "$tmp/Drop.lkjir"
sed '/^@38:9 drop 16$/d' "$tmp/Missing.lkjir" > "$tmp/Omitted.lkjir"
# Make the receiver mutable and use a correctly typed replacement value so
# shape/permission validation reaches the marked payload's Assign rule.
sed '/^fn "compensate"/,/^endfn$/ {
    s/^local "pending" 24 let$/local "pending" 24 mut/
    /^@29:19 read 2 move 0 field 0$/a\
@29:19 assign 2 0 field 0
}' "$tmp/Good.lkjir" > "$tmp/Replace.lkjir"
sed 's/^@29:19 read 2 move 0 field 0$/@29:19 intrinsic 2 "box_new" 0/' "$tmp/Good.lkjir" > "$tmp/Intrinsic.lkjir"
# Lower a real generic Option<Pending> in the unmarked program. Reapplying
# the marker isolates the type edge from any later ownership fault.
sed '/^    let pending = Pending/a\
    let pending = Some(pending).unwrap();' "$fixtures/delivery.lkj" > "$tmp/option-source.lkj"
sed 's/^#\[must_consume\]$/\/\/ unmarked for raw producer/' "$tmp/option-source.lkj" > "$tmp/option-unmarked.lkj"
"$compiler" ir "$tmp/option-unmarked.lkj" --no-store -o "$tmp/option-unmarked.lkjir"
sed 's/type "Pending" struct move/type "Pending" struct consume/' "$tmp/option-unmarked.lkjir" > "$tmp/Option.lkjir"

cat > "$tmp/expected" <<'OUT'
request=41 done=true r1=true r2=true trace=AB eof=true
request=41 done=false r1=false r2=false trace=AR eof=true
OUT

for caseName in Good Missing Early Drop Omitted Replace Intrinsic Option; do
    ir="$tmp/$caseName.lkjir"
    proof="$tmp/Bound$caseName.lean"
    "$lean" --run formal/DeliveryRows.lean "$ir" "$proof"
    # Function ID, instruction ordinal within the body, and source token.
    case "$caseName" in
        Good)
            expected='.ok [⟨0,12,"@24:1"⟩,⟨1,10,"@28:1"⟩,⟨2,25,"@40:9"⟩,⟨2,42,"@33:1"⟩]'
            ;;
        Missing) fid=2; ord=13; pos=38:9; diag=E_OBLIGATION; reason='live must-consume obligation' ;;
        Early) fid=2; ord=17; pos=40:9; diag=E_OBLIGATION; reason='live must-consume obligation' ;;
        Drop) fid=1; ord=0; pos=29:19; diag=E_OBLIGATION; reason='live must-consume obligation' ;;
        Omitted) fid=2; ord=24; pos=40:9; diag=E_IR; reason='return leaves a value without an explicit drop' ;;
        Replace) fid=1; ord=1; pos=29:19; diag=E_OBLIGATION; reason='cannot replace an obligation payload' ;;
        Intrinsic) fid=1; ord=0; pos=29:19; diag=E_OBLIGATION; reason='intrinsics cannot transfer or discharge an obligation' ;;
        Option)
            expected='.error (.atType 29 "variant \"Some\" \"0\" 24")'
            pos=1:1; diag=E_OBLIGATION; reason='must-consume type cannot be nested or borrowed'
            ;;
    esac
    if [[ $caseName != Good && $caseName != Option ]]; then
        expected=".error (.atRow ⟨$fid,$ord,\"@$pos\"⟩)"
    fi
    printf 'theorem observed : verdict rows = %s := by rfl\n#print axioms observed\n' "$expected" >> "$proof"
    if [[ $caseName == Good ]]; then
        cat >> "$proof" <<'LEAN'
theorem allLiveAccounted : AccountedFile rows := file_accounts (by rfl)
#print axioms allLiveAccounted
LEAN
    fi
    compile "Bound$caseName" "$proof"
    for engine in check native interpreter; do
        args=(run "$ir" --engine "$engine")
        [[ $engine != check ]] || args=(check "$ir")
        rc=0
        "$compiler" "${args[@]}" --no-store >"$tmp/out" 2>"$tmp/err" || rc=$?
        if [[ $caseName == Good ]]; then
            [[ $rc == 0 && ! -s $tmp/err ]]
            if [[ $engine == check ]]; then [[ ! -s $tmp/out ]]; else cmp "$tmp/expected" "$tmp/out"; fi
        else
            [[ $rc == 1 && ! -s $tmp/out && $(wc -l < "$tmp/err") == 1 ]]
            grep -Fq "$ir:$pos: $diag " "$tmp/err"
            grep -Fq "$reason" "$tmp/err"
        fi
    done
    printf '%s: %s (check, native, interpreter)\n' "$caseName" "$expected"
done
