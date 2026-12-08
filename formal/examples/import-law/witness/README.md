# Three-key order witness

From the repository root, use a compiler built from the experiment's base or head.

```sh
sh tools/bootstrap.sh
sh tools/witness-law-test.sh target/lkjscript target/witness-law-evidence
```

The second argument is an optional new directory for unit logs, program output
and emitted lkjscript IR. The test creates and removes its own sources, stores
and executables.

The three distinct keys are `A`, `B` and `C`. The oracle checks all nine
ordered pairs for valid comparison signs, reversal and equality, and all 27
ordered triples for transitivity. Native and interpreter runs agree on the
lawful order and on the three failed triples after changing only `compare`
to order `A < B < C < A`.

The existing v1 counter claim gives its initializer 256 seeds. The authored
initializer maps the first 27 seeds to the order test and keeps the existing
counter's seed-to-count model. The local scalar control publishes and replays
512 counter states per build. Moving the identical scalar helper to an import
or using a local fieldless enum independently fails fragment admission. The
manifest with the order test fails at `client::triple_holds` before it checks
any pairs or triples, with either selected comparator. Every refusal preserves
the previous executable bytes. The previous lawful-order executable comes
from a build with the transition claim removed.
