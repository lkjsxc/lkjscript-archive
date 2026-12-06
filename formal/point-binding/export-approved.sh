#!/usr/bin/env bash
# Export only the data inside the actual kernel-checked certificate definitions.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(realpath "${1:-target/point-binding}")
lean=${LEAN:-lean}
export LEAN_PATH="$out/lean"
test -f "$out/verified"
for name in Base Matrix; do
    "$lean" -DwarningAsError=true -o "$LEAN_PATH/${name}Proof.olean" "$out/$name.lean"
done
cat > "$out/ExportApproved.lean" <<'PROOF'
import BaseProof
import MatrixProof
open Lkj.PointBinding
def save (dir label : String) (c : Certificate) : IO Unit := do
  IO.FS.writeFile (dir ++ "/" ++ label ++ ".approved.lkjir") (String.intercalate "\n" c.rows ++ "\n")
  let s := c.site
  IO.FS.writeFile (dir ++ "/" ++ label ++ ".approved.site") s!"{s.function} {s.pc} {s.descriptor} {s.index}\n"
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  save dir "base" BaseProof.cert
  save dir "matrix" MatrixProof.cert
PROOF
"$lean" -DwarningAsError=true --run "$out/ExportApproved.lean" "$out/cases"
for case in base matrix; do
    cmp "$out/cases/$case.selected.lkjir" "$out/cases/$case.approved.lkjir"
    cmp "$out/cases/$case.site" "$out/cases/$case.approved.site"
done
