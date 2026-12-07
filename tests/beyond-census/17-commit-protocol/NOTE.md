# Protocol completion on every path

Closest Rust: a transaction guard type with `#[must_use]`. A refactor to `?` drops an open
batch on the error path without complaint; Drop-based rollback is implicit and cannot be
required to be an explicit decision. A linear `Batch` would make commit-or-rollback a checked
obligation on every exit, including `?`. On successor main `#[must_consume]` is ignored.
