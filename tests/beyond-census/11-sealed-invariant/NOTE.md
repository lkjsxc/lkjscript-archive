# Sealed owner invariants

Closest Rust: `mod gauge { pub struct Percent { value: u8 } ... }`. Rust privacy is per
module, so every function in `gauge` may build `Percent { value: 250 }` or write the field;
the invariant is a convention. A sealed owner admits construction and field access only in
the owner's own methods, so the invariant is checked once. Since successor `81c60652f`,
`#[sealed]` is enforced at the *checking-unit* boundary, and a standalone program is one
checking unit, so both module-level twins still publish. A unit boundary alone is not beyond
Rust (private fields already stop another crate); the gap is an owner boundary finer than
the unit, the step the sealed-owner design names (#11).
