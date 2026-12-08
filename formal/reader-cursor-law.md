# Client-owned Reader cursor law

A reader starts at position `p = 0` in an immutable input slice `B` of length `L`. The identity of `B` includes its backing storage, starting offset, extent and live shared loan. An offset provider stores `at = p`. A remaining-count provider stores `left = L - p` and recovers `p = L - left`. For both, the cursor word lies in `0..=L`. The constructor must establish this relation for every input, including a subslice of a larger allocation. Every public operation must preserve it.

The client supplies ordinary total model functions, selected by its unit manifest as in the [counter experiment](https://github.com/lkjsxc/lkjscript-archive/tree/0d839ca0da029cb09e4216edc7601b9cab4ce21a/formal/examples/import-law/transition). For a valid position, the step below returns success, byte count and next position. The success payload is the interval `B[p..next]`. Failure returns `None`.

```rust
pub fn initial() -> usize { 0 }
pub fn step(len: usize, p: usize, n: usize, exact: bool) -> (bool, usize, usize) {
    let left = len - p;
    if n <= left { (true, n, p + n) }
    else if exact { (false, 0, p) }
    else { (true, left, len) }
}
```

Both request modes succeed with an empty interval for `n = 0`, including at EOF. An up-to request for four bytes with two left returns those two and reaches EOF. At EOF it succeeds with an empty interval. An exact request for four with two left fails and preserves both bytes for a subsequent read. Splitting the modes lets the client ask for a short success and also require an atomic fixed-width read.

The [sealed fixture](../tests/fixtures/package-rule/borrowing/owner.lkj) mirrors [the decoder](../src/ir_binary.lkj). Its `byte()` and `fixed()` select exact widths 1 and 8. On success their client models project the first byte and the unsigned little-endian word, respectively. For the word, byte `B[p+i]` supplies bits `8*i..8*i+7` for each `i` from 0 to 7. The up-to operation is an additional fixture obligation. A second reader over the same `B` retains its own position `q` on every exit. The two receiver slots are disjoint, the selected call has exclusive access to the first, and its only shared storage is immutable input. Check that the entire call and cleanup closure respects that frame.

## Replay and refusal

Bind the client's model and reachable import slots, the sealed provider, its private abstraction function, and every selected callee to the authenticated bodies used for publication. Symbolically replay model and implementation under `0 <= p <= L <= usize::MAX` and arbitrary `usize` requests. Split at the actual branch guards. Prove every subtraction, addition, index and slice bound before applying it. Carry the input's origin and absolute offset through every view. Compare origin and both endpoints even for an empty returned view. A loaded byte denotes the immutable input at its proven index. Compare the eight load and shift positions for a fixed word, expanding its literal eight iterations. This covers all input contents, lengths, cursor positions and requests. Reject any unproved path, extra trap, wrong exit, frame violation or unknown instruction at the law boundary.

An exact eight-byte request with seven bytes left detects a provider that consumes before returning failure. An exact eight-byte request with eight left detects one that always reports short, and an up-to request with enough bytes detects a provider that always returns too few. Run each replacement cold and fully warm against the same client and publication path. Check refusal and compare the previously published executable byte for byte after each attempt.

## Cost to record at implementation

Reuse the counter's publication judgment and client-selected source model. The design adds zero IR rules and zero proposition constructors. A new proposition constructor fails the experiment. The symbolic bounds, provenance, bit projections and exit comparison extend the trusted replayer. Report actual trusted rules and replayer lines separately from each provider's abstraction/proof lines. For each encoding measure replay time for three paired empty-store and fully reused builds of the same client and compiler. Report samples, medians and reuse counts. This design has no implementation measurements yet.
