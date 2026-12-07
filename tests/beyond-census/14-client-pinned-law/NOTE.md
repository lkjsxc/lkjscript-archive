# Client-pinned import laws

Closest Rust: `quota::clamp(i64) -> i64` in a dependency, documented to return 0..=100.
A new version that stops clamping keeps the signature, so `cargo update` builds and the
client's table index panics later. Here the client cannot yet pin the law it relies on:
a provider that drops its `#[ensures]` is accepted, and one that keeps and violates it traps
R0010 only on the violating call. Queue #10 (scalar import law 74652428d, then the bounded
counter) is the route to refusing both in the unchanged client's build.
