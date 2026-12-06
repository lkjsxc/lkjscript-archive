#!/usr/bin/env bash
# A private factory can remain callable from owner bodies while its template
# placeholder stays unavailable as an authenticated client function.
set -euo pipefail
cd "$(dirname "$0")/.."
compiler=$(realpath "${1:-target/lkjscript}")
mkdir -p target
work=$(mktemp -d "$PWD/target/seal-exports.XXXXXX")
trap 'status=$?; if ((status)) && [[ -e "$work/log" ]]; then tail -35 "$work/log" >&2; fi; rm -rf "$work"' EXIT
umask 077
mkdir "$work/src" "$work/store"
head -c 32 /dev/urandom > "$work/key"
cat > "$work/src/units.lkj" <<'LKJ'
const UNITS: &[&str] = &["state=state.lkj", "app=app.lkj"];
const DEPENDS: &[&str] = &["app=state"];
const ENTRY: &str = "app::main";
LKJ
cat > "$work/src/state.lkj" <<'LKJ'
#[sealed] pub struct Count { value: i64 }
#[authority()] fn private_factory(x: i64) -> Count { Count { value: x } }
impl Count {
    #[authority()] fn private_read(&self) -> i64 { self.value }
    #[authority()] pub fn read(&self) -> i64 { self.private_read() }
}
mod detail {
    use super::Count;
    pub struct Factory;
    impl Factory {
        #[authority()] pub fn private_associated(x: i64) -> Count { super::private_factory(x) }
    }
    pub struct Named;
    impl Named {
        #[authority()] pub fn selected_factory() -> Count { super::private_factory(42i64) }
    }
    #[authority()] pub fn private_path(x: i64) -> Count { super::private_factory(x) }
    #[authority()] pub fn selected() -> Count { private_path(42i64) }
}
pub use self::detail::selected as open;
pub type FactoryAlias = detail::Named;
pub fn make_template<T: Copy>(_: T) -> Count { private_factory(42i64) }
pub fn read_template<T: Copy>(_: T, value: &Count) -> i64 { value.private_read() }
pub fn path_template<T: Copy>(_: T) -> Count { detail::private_path(42i64) }
pub fn associated_template<T: Copy>(_: T) -> Count { detail::Factory::private_associated(42i64) }
LKJ
cat > "$work/src/app.lkj" <<'LKJ'
pub fn main(mut out: Stdout) { let n = crate::state::open().read(); assert_eq!(n, crate::state::FactoryAlias::selected_factory().read()); out.write(format!("{n}\n").as_bytes()); }
LKJ
opts=(units.lkj --source-dir "$work/src" --library-dir library --store "$work/store" --store-key "$work/key" --stats)
"$compiler" build-units "${opts[@]}" --grant out -o "$work/positive" > "$work/log" 2>&1 || { cat "$work/log" >&2; exit 1; }
[[ $("$work/positive") == 42 ]]
grep -Eq '^LKJSCRIPT_UNIT_AUTHORITY unit=state function=state::detail::selected ' "$work/log"
if grep -E '^LKJSCRIPT_UNIT_AUTHORITY unit=state .*private_(factory|read|path|associated)' "$work/log"; then exit 1; fi
for denied in private_factory private_read private_path private_associated; do
    if [[ $denied == private_factory ]]; then
        echo 'pub fn main() -> i64 { crate::state::make_template(0usize).read() }' > "$work/src/app.lkj"
    elif [[ $denied == private_associated ]]; then
        echo 'pub fn main() -> i64 { crate::state::associated_template(0usize).read() }' > "$work/src/app.lkj"
    elif [[ $denied == private_path ]]; then
        echo 'pub fn main() -> i64 { crate::state::path_template(0usize).read() }' > "$work/src/app.lkj"
    else
        echo 'pub fn main() -> i64 { let x = crate::state::open(); crate::state::read_template(0usize, &x) }' > "$work/src/app.lkj"
    fi
    if "$compiler" check-units "${opts[@]}" > "$work/log" 2>&1; then echo "$denied template admitted" >&2; exit 1; fi
    grep -E "E_SEAL .*$denied.*private to its defining unit" "$work/log" || { cat "$work/log" >&2; exit 1; }
done
echo 'ok private unit helpers, visible exports and template call sites'
