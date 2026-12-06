# Restricted vector program-point binding (experimental)

This is an external Lean-only composition of formal3/point-binding and
formal5/formal6. It does not change IR, the checker, the compiler, the runtime,
or the production certificate format. It is not an optimization permission.

## Replay

From this worktree, using an independent detached stack and Lean 4.19.0:

```sh
git worktree add --detach target/stack be4fe3917
(cd target/stack && LKJSCRIPT_GATE_JOBS=4 sh tools/bootstrap.sh)
LEAN=/path/to/lean-4.19.0-linux/bin/lean bash formal/vector-binding/replay.sh
```

Optionally set `LKJSCRIPT_P7_RUNTIME` to the historical P7
`runtime-mut1.lkj` to require byte identity to the generated edit.
No shared gate or mutable runtime files are used. Receipts (selected IR,
quoted sources, engine outputs, timings, axiom audit) are under
`target/vector-binding/`. The script refuses a wrong or dirty stack and
unexpected diagnostics, results or audited axioms. The engine-output
expectations are tied to the pinned stack, not a portability promise.

## What is proved

* `VectorBinding` recognizes the complete selected body, relevant type and
  destructor rows, all operands, and the unique target numeric site
  (function 0, instruction 22, descriptor 1, receiver 15, item 14).
  The in-memory experimental binding additionally compares complete quoted
  rows, the recognized runtime reallocation body, and native source
  snippets. The exact-image discipline follows point-binding; a push site
  is not a source span or a pointer value. The runtime is included because
  the selected IR alone is identical under the good and P7 overrides.
* `VectorPoint.Live` records descriptor-local origin, actual initialized
  extent and capacity, live allocation incarnation, well-formed metadata,
  ordered owned prefix, and absence of shared loans. `Armed` ties the
  exclusive receiver and pending non-Copy item to the current loop visit.
  The successful null seed starts from an empty projected heap and the
  allocator placement law; it is separate from formal6's non-null theorem.
  Its allocation/move schedule is checked by `seed_effect`.
* `VectorFlow.loop_invariant` uses formal3's Reach induction over the
  closed decoded CFG. It does not assume a push-site invariant on an
  incoming edge. Non-full success proves actual append; full success calls
  formal6's bound native theorem and proves the new incarnation, prefix,
  extent and retirement. `success_ownership` proves validity, exclusive
  ownership and exactly conserved ordered inventory at the success point,
  before incrementing the loop counter. The backedge restores the
  counter/length correspondence. Failure keeps the pre-push projected
  descriptor and heap but has no continuation. It is not the hypothetical
  recoverable push in formal5.
* `bound_point` and `bound_full` compose the image check, Reach predicate,
  and formal6's preconditions/outcome without a caller-supplied vector
  invariant. The full branch is a 32-byte to 64-byte pooled allocation at
  length 4; arbitrary *valid* host placement and terminal refusal remain
  the existing host assumptions.

## Controls

| Specimen | Numeric site (function/PC) | Native | Interpreter | Lean |
|---|---|---|---|---|
| Non-Copy loop | 0/22; growth at counter 4, revisit at 5 | 45 | 45 | exact binding and both visits |
| Historical P7 runtime edit, same loop | 0/22 | 45 | 45 | rejects runtime and fifth append |
| Retained length-derived index | 0/29, use 0/32 | 45 | 45 | own binding rejects; captured index fact fails after move and backedge |
| Shared element loan | raw 0/24, borrow 0/22, later read 0/25 | E_BORROW | E_BORROW | raw own-site shape, no exclusivity |
| Allocation refusal treated as success | 0/22, terminal cut 48 (not a real instruction) | R0006 with forced runtime analogue | 45 with same override | actual modeled refusal reachable; success fact and edge impossible |
| Historical P7 Copy-i64 probe | separate historical program | 1662 with P7 (2080 good) | 2080 | independently reproduces engine discrepancy |

A surviving scalar index is not itself invalidated. Its old evidence is;
a new fact for that same index and current incarnation is provable. The
retained-index control is conservatively refused as a whole by this
closed checker. The actual source loan is unadmitted, so there is no
selected admitted loan image; the raw-IR counterpart also refuses admission.
The forced-failure runtime is not evidence of a real OS OOM. The interpreter
does not exercise the native allocation runtime override in these runs.

## Trust and limits

This is a restricted projection, not a mechanized forward simulation of
the admitted compiler, every machine instruction, or the interpreter.
The decoder recognizes one complete body with fixed typed slots and
literal loop bounds. The retained-index body's extra scalar operations
are manually projected onto the same vector transitions at its decoded
sites. The empty custom destructor gives a move-only eight-byte Item;
the unique value/counter represents its identity in this particular
program, not an ownership representation for arbitrary element types.

HostLaws, NativeLaws, InitialPlacement and HostAddress retain the
formal6 assumptions on allocator metadata, non-overlapping placements,
copy order, actual capacity, physical retirement, descriptor/word
interpretation, move/drop effects and trap order. The shell guards pin
the relevant source and emitter slices; they are not a formal link to
machine code. Initial allocation failure and final cleanup are outside
the loop's Reach projection. No proof here authorizes a removed check.
A general actual-IR forward simulation and independently validated
lowering remain prerequisites to comparing container vocabulary against
a permission core for D4.
