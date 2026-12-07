# Must-consume values

Closest Rust: `#[must_use] struct Hold`. `#[must_use]` warns only for an unused expression
result; dropping a bound value, an early `return`, or `drop(hold)` is silent. Linear types
are not expressible in Rust. On successor main, `#[must_consume]` is accepted and ignored
(both twins publish). The obligation branch (lkjscript-obligation-1207, `a318ae6ca`) refuses
them with `E_OBLIGATION`; the census flips to beyond when it lands.
