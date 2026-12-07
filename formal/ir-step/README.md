# Selected IR row relation (Lean-only experiment)

One typed row decoder and one logical step relation now underlie both the
bounded slice read and the moving-vector program-point proofs. The actual
selected function is decoded in its entirety, including unreachable rows;
numeric function/PC/operand binding remains exact. No production compiler,
runtime, IR, or certificate format changes. No native guard omission is
authorized.

## Replay

In an independent worktree, with the D3 stack object and Lean 4.19.0 available:

```sh
git worktree add --detach target/stack be4fe3917
(cd target/stack && LKJSCRIPT_GATE_JOBS=4 sh tools/bootstrap.sh)
export LEAN=/absolute/path/to/lean-4.19.0-linux/bin/lean
bash formal/ir-step/replay.sh
```

Optionally set `LKJSCRIPT_P7_RUNTIME` to the historical P7 mutant file
to require byte identity. The combined replay includes stock native and
interpreter results, exact selected-IR quotation, both kernel proof
matrices, row/edge and mutation audits, and the separate historical
FreshPoint library replay. To omit only that separate library replay set
`LKJSCRIPT_STEP_REPLAY_REAL=0`. Output is under `target/ir-step/`; the
detached stack must be pristine at entry and exit. `verified` means proof
and engine replay only, not permission to modify generated code.

## The checked relation

* `IRStepDecode`: typed whole-local declarations, slice and one-word
  move-only element shapes, the element's empty destructor, and exact
  entry-contract shape. The admitted rows are nonnegative int, unit,
  whole copy/move/assign/drop, checked +/−/*, < / <=, !, slice index read,
  single-vector new, struct, whole/shared-index borrow, vec_len, vec_push,
  indexed field read, shared item dereference, and structured
  if/else/end/loop/break/continue/return. No general calls, arbitrary
  projections, view-range, arbitrary labels or other opcodes. Every
  structured successor is resolved to a numeric PC; unknown syntax,
  malformed nesting and out-of-range targets refuse.
* `IRStep`: a state records the value and liveness of each typed local,
  owned vector content and loans. Consumption clears the slot; assignment
  may overwrite an initialized mutable scalar, not an owned value.
  Borrowing checks exclusivity; vec_len consumes the shared receiver;
  vec_push consumes the exclusive receiver and item, checks no other
  loans, and has distinct append and terminal failure edges. Scalar
  length evidence records owner and extent revision; copies/arithmetic
  retain it, incompatible evidence conflicts, moving the owner kills it,
  and every successful append makes it stale. Constant numeric indexes
  are checked afresh against the current extent. Trap and return cuts
  cannot continue.
* The point numeric domain is the quotient below/equal/above the entry
  count. The actual decoded precondition supplies the extent's rank.
  Arbitrary arithmetic results overapproximate all ranks and possible
  traps. Rank comparison and entry/result coverage are proved. The vector
  domain uses exact nonnegative words and checks the actual ordered
  unique prefix 0..5, the physical bound inherited from formal6. Negative
  signed normal results are unsupported, not invented traps.
* Joins union entire reached states. The finite search proposes a table
  by actual PC; the kernel checks the entry and every successor's
  membership, safety and physical delta obligation. Fail-fast search
  retains the refusing state. `reachable` proves coverage of
  formal3 `Reach`, and `discovered_reachable` proves that every stored
  state has a path in that same relation. Fuel exhaustion cannot certify
  an unclosed table.
* `PointBinding.bound_read` derives rank separation at the actual
  indexed slice read and proves equality of the guarded and backing
  read on represented concrete words. No compressed bounded-loop CFG
  or loop-shape recognizer remains in this binding.
* `VectorFlow` attaches formal6 backing effects to those same logical
  edges. A reachable nonempty vector has the live, ordered, valid
  physical prefix with matching length; seed, append, failure, dispose
  and keep are transferred by delta, not fixture PC. The checked
  receiver and pending item arm the backing at a push. `bound_point`
  and `bound_full` derive the actual site preconditions and formal6's
  growth/retirement law; `reached_index` derives a current physical
  index observation. `IRStepTrace` constructs actual Reach witnesses
  through these effects using the reference host/native model and a
  checked placement predicate. The third program `loan-refresh.lkj`
  runs through a real shared loan, drop, push and freshly stamped read;
  no new specimen-specific transfer is needed.

The independent `audit.mjs` extracts parser operand positions from the
pinned source. `IRStepAudit.lean` checks typed row effects and structured
successors, including unknown unreachable rows. A reversed assignment
decoder and a length-stamp erasure mutant compile but fail the respective
audit. This audit is not a formal equivalence proof of the production
parser or checker.

## Remaining boundaries

The result is universal over reachable states of the admitted row model,
not a verified production engine. Exact quotation and admission, faithful
word/descriptor/opcode/branch interpretation, concrete rank representation,
native emission/ABI and host allocation behavior remain boundaries.
The vector proof reuses formal6's allocator/native source recognition,
placement, HostLaws and NativeLaws. Initial allocation failure, terminal
trap order, final cleanup/destructor execution and machine memory access
are not fully refined. The single-vector and finite prefix restrictions
are experiment scope, not IR design proposals. General calls, arbitrary
aliasing, symbolic vector bounds, other container types and a second
architecture are unproven. The checker refuses rather than filling an
unsupported gap with a fact.
