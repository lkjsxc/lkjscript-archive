# Conservation of linear values in containers

Closest Rust: `Vec<Job>` with a `#[must_use]` Job. `truncate`, `clear` or simply letting the
Vec go out of scope drops pending jobs; Rust cannot state that every element leaves through
`serve`. On successor main the marker is ignored. The obligation branch refuses nested
must-consume values outright ("cannot be nested or borrowed"), so even the right program
needs queue step 5 (#12): conservation by admission for linear elements in containers.
