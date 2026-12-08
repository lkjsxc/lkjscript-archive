# Sealed owner invariants

Closest Rust: `mod gauge { pub struct Percent { value: u8 } ... }`. Rust privacy is per
module, so every function in `gauge` may build `Percent { value: 250 }` or write
the field. lkjscript enforces `#[sealed]` and `sealed` at the defining checking
unit. The two twins run within one checking unit and both publish. A separate
[cross-unit constructor](../../fixtures/linear-sealed/cross-unit-forge.lkj)
is refused by [the focused runner](../../../tools/linear-sealed-test.sh).
The open #11 question is an owner boundary finer than the checking unit.
