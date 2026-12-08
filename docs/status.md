# Status — 2026-12-08

## Compiler

[Refusal yield](refusal-yield.md) · [Authenticated unit refusal yield](refusal-yield-units.md)

- Scalar, view and owned Vec/String guards support entry snapshots and exact widened `usize` deltas. Generic, inherent and trait guards run on both engines and survive authenticated units. [Specifications](language.md#function-specifications)
- Track D proves literal `usize` return bounds, direct-call preconditions and constant indices into immutable slices under checked length guards. [Proof rules](ir.md#function-specifications)
- Authority ceilings cover functions, traits, dyn/shared callables and owned-dyn
  cleanup. Unit ceilings preserve callers after in-ceiling host edits.
  [Authority ceilings](language.md#declared-authority-ceilings)
- World pipes and Unix listeners pass on both engines. [Contracts](language.md#world-and-capabilities)
- Borrowed/owned dyn passes 5 IR refusals, 24 Rust drop-order comparisons and seed fixed point.
  [Borrowed objects](language.md#borrowed-trait-objects), [owned objects](language.md#owned-trait-objects), [document revision](../examples/README.md#document-revision)
- The [checked package rule](../formal/package-rule.md) admits `Vault<T>`
  transfers and `Stack<T>::peek(&self) -> Option<&T>` at opaque owned T.
  A lifetime-only sealed `Reader<'a>` uses the ordinary unit seal. Both
  fixtures return 42 on native and interpreter, and adding a private scalar
  field preserves zero checked consumer bodies. Linked interpreter controls
  check family access and selected Option envelopes per operation frame.
  Lean proves full declared-brand access and normal single-payload transfer for
  decoded straight-line make/take at i64, affine Item and client-Drop Item. It does
  not authenticate those brands, execute destructors/effects, cover production
  CFGs, or prove native refinement; its restricted declaration schema and unverified
  fixture quotation remain explicit boundaries. The [D1 probe](../formal/generic-owners.md)
  retains the ordinary generic limitations that motivated this bounded extension.
- Authored [counter](units.md#finite-transition-laws) and [Reader](units.md#reader-cursor-laws)
  laws replay at unit publication, including fully reused builds. The Reader
  compares sealed offset and remaining-count implementations against a
  client-selected model with symbolic slice bounds and octet positions.
- [Linear owners](language.md#linear-values-and-normal-return-obligations)
  can move through a closed `?Drop` pair and through vector push and pop.
  Cleanup checks variant absence and exact vector emptiness on every normal
  path. The delivery fixture checks runtime-sized rollback against the
  recipient provider. [IR rules](ir.md#linear-structs-and-containers)
- Checker admission rejects persistent body claims as evidence. The real checker
  unit fixture rechecks and relinks the checker after a private body edit and
  reuses both neighboring units. [Checker partition](units.md#real-compiler-checker-partition)
- Units recheck `revision`, reuse `app`. Method edits: one definition/body,
  42.03 to 9.52 s. Compact topology: -7.06% warm wall. Parse packs: 312/313
  reused, parse 2.216 to 0.966 s, wall 7.828 to 6.803 s. Arithmetic and
  renames replay one body. Shifted expression/pattern/block parse suffixes
  relocate; other bases stay exact. Shifted frontend topology still misses.
  [Unit contracts](units.md), [warm re-check](../bench/compiler-warm-check.md), [unit scale](../bench/unit-scale.md#at-fixed-checking-frontier)
- `contracts-unchanged` guards checked edits. Moved guards pass and changed or deleted graphs refuse atomically.
  [Checked editing](structure.md#inspecting-function-specifications)
- Stranger had 51 submissions across 49 inputs. Luna repeated commands in 5/20
  cases, all passing. The reverted change-surface query resolved 0/4 blockers;
  checker passes fell from 5/14 to 3/14.
  [Stranger benchmark](../bench/compiler-stranger.md#full-luna-commands-repeat)
- Checked cells preserve 112 checked objects and 7,352 item identities in the unchanged-source census.
  [Census](real-programs.md#checked-cells-in-the-pinned-census), [Compiler rules](compiler-rules.md#recovery-in-refused-roots)
- Isolated copied harnesses derive their module closure; explicit roots refuse missing
  compiler dependencies in the fast landing preflight.
- Native gate, real-program host tools and advisory Rust witness passed on
  main at `368f1e7fc`. [Hosted check](https://github.com/lkjsxc/lkjscript/actions/runs/47630258842/attempts/1)

## Next

Measure private helper-body edits across consumers before extending the checked
leaf-callee rule to trait witnesses or library-scale families.
The current proof covers normal-return decoded straight-line package controls;
production control flow and T-destroying templates are outside that theorem.

`Fn` and `FnMut` lending bounds use checked argument origins on both engines.
[Declared regions and closures](language.md#declared-regions-and-closures)
Named functions as callable values remain the next producer-only language work.
Revisit query/help growth, predicate syntax and large-body edits when an observed
workload gives them priority.

## Programs

Authenticated `components`/`app` document: native/whole-interpreter output
parity, in-ceiling method edit rechecks only components, predicate/authority
changes reject stale authenticated imports.

<!-- numeric-evidence-v1 sha256:53c52136581be3be25a96ff0bfa4e7077207da1e8f75548cc3aaa456e746a484 -->

The numeric evidence is bound by the canonical digest. Bootstrap starts from published core128 native fd83ea00de8b306e44534b50bdee0da47464e2c096a36c2567e2699a2cb1ec86 and seed 4bbd931edf8422044cb61acfc6c3c4fba580a0d61e7283474ba624b9696f90a3. First and reproduced numeric generations are byte-identical; final acceptance accounting is bits: reused exact first-producer evidence, rhs: reused exact first-producer evidence, range: reused exact first-producer evidence. Core34/strict76 and parent CI are retained history, not fresh numeric proof.

The published [core source facade](../bench/core-facade.md) and its earlier runtime/source slices remain the parent proof at core128, with independently verified completed gate and witness CI.
The current [ordinary numeric source traits](../bench/numeric-traits.md) proof has 37/74 focused routes, 13 Rust values and 24 verdicts (20 matching refusals plus four conservative boundaries), and 200/400 prior routes. First bits/RHS/range evidence and final exact-producer reuse are counted separately.
The actual four-worker full gate passes in 1382.636 seconds with 6840 fresh case requests and zero request reuse. Its current IR artifact records 128 mutants and 0 findings. The separate real-program run passes 18 provenance controls, eight original Levenshtein tests on each engine, and 7,239 native corpus rows. Pending populations remain in their separate raw receipts; they are not added together.
Twelve unchanged-source observations across six projected roots give nom 45 -> 45 classified, 0 prior-unclassified, 0 recovery; dom 39 -> 39 classified, 0 prior-unclassified, 0 recovery; sozu 968 -> 968 classified, 34 prior-unclassified, 18 recovery. The actual changed diagnostic-stream count is 0; new unclassified identities are zero. Original source/projection bytes are unchanged. These refusals do not admit a whole foreign root or execute nom's own tests.
The ordinary numeric slice retains its declared trait/application identity and source obligations. Later receiver, regional, static-field, function-item, equality, callable and associated-implication work is not claimed by this landing. Exact-head numeric hosted CI remains a later publication observation.
