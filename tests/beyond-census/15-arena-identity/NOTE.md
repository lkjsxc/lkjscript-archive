# Branded handles

Closest Rust: `slotmap::SlotMap<DefaultKey, Node>` or a typed arena: keys are not branded by
their map, so a key from another map of the same type silently addresses a different element
(or misses). GhostCell-style invariant-lifetime brands can refuse it, but only by opting in to
a closure-scoped API. Here the foreign handle publishes and prints a wrong sum (20, not a
miss). lkjscript-arena-identity-1207 turns it into a run-time miss; refusing it before
publication needs a static brand (proposed `E_BRAND`).
