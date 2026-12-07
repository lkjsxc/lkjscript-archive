#!/usr/bin/env bash
# Optional witness: only World/Stdout adapters and entry naming differ.
# The authored expected stdout remains the independent oracle.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${LKJSCRIPT_AFFINE_RUST_OUT:-target/affine-arrays-rust}
mkdir -p "$out"
rustc --version > "$out/compiler.txt"
printf 'case\ttrace\n' > "$out/trace-parity.tsv"
for source in tests/conformance/affine_arrays/{zero,one,many,early_break,early_return,partial_named,partial_temporary,partial_return,branch,nested,boxed,iterator_drop,iterator_back}.lkj; do
    name=${source##*/}; name=${name%.lkj}
    sed 's/pub fn main(/fn scenario(/' "$source" > "$out/$name.rs"
    cat >> "$out/$name.rs" <<'RS'
struct World;
struct Stdout;
impl World { fn stdout(&mut self) -> Stdout { Stdout } }
impl Stdout { fn write(&mut self, bytes: &[u8]) { std::io::Write::write_all(&mut std::io::stdout(), bytes).unwrap(); } }
fn main() { scenario(World); }
RS
    rustc --edition=2024 -Awarnings "$out/$name.rs" -o "$out/$name" 2> "$out/$name.build.stderr"
    "$out/$name" > "$out/$name.stdout" 2> "$out/$name.stderr"
    hex=$(sed -n 's@// expect: output @@p' "$source")
    : > "$out/$name.expected"
    for ((index=0; index<${#hex}; index+=2)); do printf '%b' "\\x${hex:index:2}" >> "$out/$name.expected"; done
    # Exactly-once identity is the independent witness claim. Keep and report
    # trace differences: lkjscript specifies declaration-order remainder cleanup,
    # whereas Rust's partial-array cleanup can use a different order.
    od -An -tu1 -v "$out/$name.expected" | tr ' ' '\n' | sed '/^$/d' | sort -n > "$out/$name.expected-owners"
    od -An -tu1 -v "$out/$name.stdout" | tr ' ' '\n' | sed '/^$/d' | sort -n > "$out/$name.actual-owners"
    cmp "$out/$name.expected-owners" "$out/$name.actual-owners"
    parity=identical
    cmp -s "$out/$name.expected" "$out/$name.stdout" || parity=different-order
    printf '%s\t%s\n' "$name" "$parity" >> "$out/trace-parity.tsv"
    test ! -s "$out/$name.stderr"
    printf 'ok Rust owner inventory %s (%s trace)\n' "$name" "$parity"
done
