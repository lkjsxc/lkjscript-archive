# Sealed owner invariants

Closest Rust: `mod gauge { pub struct Percent { value: u8 } ... }`. Rust privacy is per
module, so every function in `gauge` may build `Percent { value: 250 }` or write the field;
the invariant is a convention. A sealed owner admits construction and field access only in
the owner's own methods, so the invariant is checked once. On successor main `#[sealed]` is
accepted and ignored (both twins publish); the compiler slice from lkjscript-sealed-owner-1207
is not on the successor, only its formal model.
