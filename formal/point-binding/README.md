# Exact selected-image point binding (opt-in experiment)

This directory is an external witness, not a production compiler feature,
certificate format, or gate. It uses the pinned D3 stack `be4fe391788a97a34fdd28a30cd2a9dd65ee89e2`
and Lean 4.19.0. The only native permission tested is the bounded-sum read.
The fresh-length replay on actual library bodies does not grant any permission
to remove native guards.

## Reproduce from this worktree

From the root of a private worktree, with the pinned stack object available:

```sh
git worktree add --detach target/stack be4fe3917
(cd target/stack && LKJSCRIPT_GATE_JOBS=4 sh tools/bootstrap.sh)
export LEAN=/absolute/path/to/lean-4.19.0-linux/bin/lean
bash formal/point-binding/prepare.sh
bash formal/point-binding/export-approved.sh
node formal/point-binding/install-experiment.mjs target/stack target/point-binding/cases
(cd target/stack &&
  target/lkjscript build src/main.lkj --library-dir library --runtime-source library/runtime.lkj \
    --inline-limit 64 --no-store -o target/point-binding-experiment)
bash formal/point-binding/run-native.sh
bash formal/point-binding/replay-real.sh
```

The stock compiler remains at `target/stack/target/lkjscript`.
Use Node only for the external audit and disposable source patch. The experiment
requires GNU time, readelf and objdump on Linux x86-64. All generated code,
compiler files, image proofs and measurement logs stay under ignored target.
The installer requires the pinned unmodified patch anchors in the private
detached stack. Do not install in a production checkout.

## What is checked

* `audit.mjs` extracts consumed and initialized slots from the production
  admission kernel, conservative killed slots from both sparse fact analyses,
  and operand positions from the IR text parser, checked against the IR
  documentation. It rejects source drift from the pinned stack. Each admitted
  row shape has a symbolic operand-order equality checked by Lean plus a
  concrete write-superset test; copy/move/assignment also check origin
  direction. Guard/read structural decoding is cross-checked with those
  effects. The intentionally swapped assignment must fail. Shared borrowing
  and range creation conservatively forget the place base in BoundsFacts.
* `PointBinding.lean` binds a certificate to every canonical input row and
  to numeric function, zero-based selected instruction, descriptor and index.
  It proves read agreement in the predecessor's typed slot model using
  ordinary kernel `decide`; no external truth flag is a proof. The positive
  and negative files are checked before export. The export reconstructs the
  exact selected image from the verified certificate and compares bytes.
* The disposable compiler uses only canonical admitted raw IR, no optimization
  after selection, no persistent cache, and the built-in runtime. It compares
  the full selected checked program serialization to the two embedded approved
  byte strings. The read must also match numeric function, instruction and
  exact nonmoving `Deref, Index(index)` projection of the bound descriptor.
  Other sites emit normally. The interpreter never takes the omission path.
  The emitter patch is deliberately not a trusted production verifier:
  the off-line proof/export/patch/build chain is a stated trust assumption.
* The original and optimized matrix fixtures agree on outputs, including an
  entry trap. All five stale-edit cases and the same-image retarget case trap
  R0003 at the selected read; their guarded native images are byte-identical
  to stock. The original pre-selection matrix image cannot inherit the
  certificate. Noncanonical input is refused. For the approved images the
  removed comparison/branch/trap block is inspected in disassembly; the
  descriptor, index, address arithmetic and backing load bytes agree.
* `FreshPoint.lean` is a separate numeric-observation rule: a checked shared
  reborrow preserves the current extent, and vec_len consumes that reference
  and returns the extent. Every visit to the first selected read follows the
  same strict guard. The header starts from arbitrary state, including
  after each backedge; only typed whole usize-slot edits can intervene.
  This is not a full instruction simulation or a proof about the second
  descriptor in a two-slice loop. `replay-real.sh` measures the first reads
  in the stock is_ascii, constant_time_eq and eq_ignore_ascii_case functions
  and in private source copies with a transparent index alias inserted.
  Their proof-only certificates bind at the new numeric site; the original
  certificate and original site fail, and the bounded-sum omission verifier
  refuses both versions. The two library directory names have equal length
  to control source-map spelling cost. Stock native and interpreter agree.
  No changes to the actual stack library are made.

## Trust boundary

The proofs assume exact quotation, production admission and faithful word,
descriptor, branch and opcode observations. They do not establish a
production-to-Lean forward simulation, allocator/loan invariants, all trap
ordering, or native machine refinement. Exact identity prevents reuse of a
verified theorem at a different image or site; it cannot make an incorrect
decoder or unmodeled transition correct. Whole-image replay is deliberately
conservative and expensive. Do not adopt a production certificate format or
license general bounds elimination from this experiment.
