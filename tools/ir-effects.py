#!/usr/bin/env python3
"""Generate the kernel's scalar-fact invalidation and the Lean transfer decoder
from tools/ir-effects.table, or with --check refuse output that differs from a
fresh generation (a hand edit or a stale table). See the table for its format."""
import argparse
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TABLE = ROOT / "tools/ir-effects.table"
KERNEL = "src/check/kernel/spec_flow/effects.lkj"
LEAN = "formal/TransferTable.lean"
LOCAL_ROLES = {"def", "use", "observe"}
KILLED_LOCALS = {"def", "use"}
LEAN_KEYWORDS = {"end": "stop", "from": "source", "at": "position"}


class TableError(Exception):
    pass


def parse_table(text):
    ops, lean = [], []
    for number, raw in enumerate(text.splitlines(), 1):
        line = "" if raw.lstrip().startswith("#") else raw.strip()
        if not line:
            continue
        words = line.split()
        where = f"table line {number}"
        if words[0] == "op":
            if len(words) < 3:
                raise TableError(f"{where}: op needs a mnemonic and a variant")
            fields = []
            for item in words[3:]:
                name, sep, role = item.partition(":")
                if not sep or not role_ok(role):
                    raise TableError(f"{where}: bad field {item!r}")
                fields.append((name, role))
            names = [name for name, _ in fields]
            if len(set(names)) != len(names):
                raise TableError(f"{where}: duplicate field")
            for name, role in fields:
                if role.startswith("place-move-") and role[len("place-move-"):] not in names:
                    raise TableError(f"{where}: {role} names no flag field")
            ops.append({"mnemonic": words[1], "variant": words[2], "fields": fields, "where": where})
        elif words[0] == "lean":
            if "->" not in words:
                raise TableError(f"{where}: lean row needs -> FLOW")
            arrow = words.index("->")
            constraints = {}
            for item in words[2:arrow]:
                name, sep, value = item.partition("=")
                if not sep or name in constraints:
                    raise TableError(f"{where}: bad constraint {item!r}")
                constraints[name] = value
            lean.append({"mnemonic": words[1], "constraints": constraints,
                         "flow": words[arrow + 1:], "where": where})
        else:
            raise TableError(f"{where}: unknown row kind {words[0]!r}")
    mnemonics = [op["mnemonic"] for op in ops]
    if len(set(mnemonics)) != len(mnemonics):
        raise TableError("duplicate mnemonic")
    return ops, lean


def role_ok(role):
    if role in LOCAL_ROLES | {"uses", "imm", "place-observe", "place-write", "place-loan"}:
        return True
    if re.fullmatch(r"flag-[a-z]+-[a-z]+", role):
        return True
    return bool(re.fullmatch(r"place-move-[a-z_]+", role))


def op_enum(source):
    """Variant -> field names of `pub enum Op` in src/ir.lkj."""
    body = re.search(r"^pub enum Op \{\n(.*?)^\}", source, re.S | re.M)
    if not body:
        raise TableError("src/ir.lkj: pub enum Op not found")
    text = re.sub(r"//[^\n]*", "", body.group(1))
    variants = {}
    for match in re.finditer(r"([A-Z][A-Za-z]*)\s*(\{([^{}]*)\})?\s*,", text):
        fields = re.findall(r"([a-z_]+)\s*:", match.group(3) or "")
        variants[match.group(1)] = fields
    return list(variants.items())


def variants_of(ops, enum):
    """Merge mnemonics per variant; one variant has one role per field."""
    merged = {}
    for op in ops:
        roles = merged.setdefault(op["variant"], {})
        for name, role in op["fields"]:
            if roles.setdefault(name, role) != role:
                raise TableError(f"{op['where']}: {op['variant']}.{name} has two roles")
    declared = dict(enum)
    for variant, roles in merged.items():
        if variant not in declared:
            raise TableError(f"variant {variant} is not in ir::Op")
        if sorted(roles) != sorted(declared[variant]):
            raise TableError(f"{variant} fields {sorted(roles)} differ from ir::Op {sorted(declared[variant])}")
    missing = [variant for variant, _ in enum if variant not in merged]
    if missing:
        raise TableError(f"ir::Op variants without effects: {', '.join(missing)}")
    return [(variant, merged[variant], not declared[variant] and variant in merged) for variant, _ in enum]


def kills(roles):
    statements = []
    for name, role in roles.items():
        if role in KILLED_LOCALS:
            statements.append(f"state.kill(eligible, *{name});")
        elif role == "uses":
            statements.append(f"state.consume(eligible, {name});")
        elif role in ("place-write", "place-loan"):
            statements.append(f"state.kill(eligible, {name}.local);")
        elif role.startswith("place-move-"):
            flag = role[len("place-move-"):]
            statements.append(f"if *{flag} {{ state.kill(eligible, {name}.local); }}")
    return statements


def kernel(ops, enum):
    lines = [
        "//! Generated by tools/ir-effects.py from tools/ir-effects.table. Do not edit.",
        "//! Every local an operation initializes, consumes, overwrites, moves or",
        "//! loans loses its checker-private scalar facts. Invalidation is a set",
        "//! operation, so the arm order carries no meaning.",
        "use crate::ir::Op;",
        "use super::State;",
        "",
        "pub(super) fn invalidate(state: &mut State, eligible: &[bool], op: &Op) {",
        "    match op {",
    ]
    for variant, roles, unit in variants_of(ops, enum):
        statements = kills(roles)
        used = [name for name in roles if any(re.search(rf"\b{name}\b", s) for s in statements)]
        if unit:
            pattern = f"Op::{variant}"
        else:
            rest = ", .." if len(used) < len(roles) else ""
            pattern = f"Op::{variant} {{ {', '.join(used)}{rest} }}" if used else f"Op::{variant} {{ .. }}"
        if not statements:
            lines.append(f"        {pattern} => {{}}")
        elif len(statements) == 1 and not statements[0].startswith("if "):
            lines.append(f"        {pattern} => {statements[0][:-1]},")
        else:
            lines.append(f"        {pattern} => {{")
            lines += [f"            {s}" for s in statements]
            lines.append("        }")
    lines += ["    }", "}", ""]
    return "\n".join(lines)


def lean_string(token):
    return '"' + token.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_row(row, ops):
    op = next((op for op in ops if op["mnemonic"] == row["mnemonic"]), None)
    where = row["where"]
    if op is None:
        raise TableError(f"{where}: no op {row['mnemonic']}")
    constraints = dict(row["constraints"])
    variable = {}
    pattern = [lean_string(op["mnemonic"])]
    invalidated = []
    flags = {}
    for name, role in op["fields"]:
        value = constraints.pop(name, None)
        var = LEAN_KEYWORDS.get(name, name)
        if role in LOCAL_ROLES:
            if value is not None:
                raise TableError(f"{where}: local {name} cannot be constrained")
            pattern.append(var)
            variable[name] = var
        elif role == "uses":
            raise TableError(f"{where}: operand lists are outside the Lean decoder")
        elif role == "imm":
            pattern.append("_" if value is None else lean_string(value))
        elif role.startswith("flag-"):
            _, yes, no = role.split("-")
            if value not in (yes, no):
                raise TableError(f"{where}: flag {name} must be {yes} or {no}")
            pattern.append(lean_string(value))
            flags[name] = value == yes
        else:
            if value not in ("whole", "deref"):
                raise TableError(f"{where}: place {name} must be whole or deref")
            pattern.append(var)
            if value == "deref":
                pattern.append(lean_string("deref"))
            variable[name] = var
        if role in KILLED_LOCALS or role in ("place-write", "place-loan") or (
                role.startswith("place-move-") and flags[role[len("place-move-"):]]):
            invalidated.append(name)
    if constraints:
        raise TableError(f"{where}: unknown fields {sorted(constraints)}")
    flow = row["flow"]
    token = lambda name: f"(← token {variable[name]})"
    if flow[0] in ("copy", "move") and len(flow) == 3 and all(n in variable for n in flow[1:]):
        expected = [flow[1]] if flow[0] == "copy" else flow[1:]
        if sorted(invalidated) != sorted(expected):
            raise TableError(f"{where}: {flow[0]} invalidates {expected}, the kernel {invalidated}")
        result = f"return .{flow[0]} {token(flow[1])} {token(flow[2])}"
    elif flow == ["forget"]:
        result = "return .forget [" + ", ".join(f"← token {variable[n]}" for n in invalidated) + "]"
    else:
        raise TableError(f"{where}: bad flow {' '.join(flow)}")
    # Bind only the locals the effect names; Lean refuses unused variables.
    pattern = [item if item.startswith('"') or item == "_" or f"token {item})" in result
               or f"token {item}]" in result or f"token {item}," in result else "_" for item in pattern]
    return f"  | [{', '.join(pattern)}] =>\n      {result}"


def lean(ops, rows):
    lines = [
        "-- Generated by tools/ir-effects.py from tools/ir-effects.table. Do not edit.",
        "import Input",
        "",
        "/-! The bounded-loop fragment's transfer decoder. Each admitted row forgets",
        "exactly the locals the kernel's generated scalar-fact invalidation forgets;",
        "unprojected copies and moves also carry the value. Other rows refuse. -/",
        "namespace Lkj.Bounds",
        "open Input",
        "",
        "inductive Transfer where",
        "  | copy (dst src : Nat)",
        "  | move (dst src : Nat)",
        "  | forget (writes : List Nat)",
        "  deriving Repr, DecidableEq",
        "",
        "private def token (s : String) := decimal s.toList",
        "",
        "def transfer : List String → Option Transfer",
    ]
    lines += [lean_row(row, ops) for row in rows]
    lines += ["  | _ => none", "", "end Lkj.Bounds", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="refuse stale or edited output")
    parser.add_argument("--table", type=pathlib.Path, default=TABLE)
    parser.add_argument("--out", type=pathlib.Path, default=ROOT, help="output root (default: repository)")
    parser.add_argument("--only", choices=["kernel", "lean"], help="generate one file")
    args = parser.parse_args()
    try:
        ops, rows = parse_table(args.table.read_text())
        enum = op_enum((ROOT / "src/ir.lkj").read_text())
        outputs = {KERNEL: kernel(ops, enum), LEAN: lean(ops, rows)}
    except TableError as error:
        print(f"ir-effects: {error}", file=sys.stderr)
        return 1
    if args.only:
        outputs = {path: text for path, text in outputs.items() if (path == KERNEL) == (args.only == "kernel")}
    stale = []
    for path, text in outputs.items():
        target = args.out / path
        if args.check:
            if not target.is_file() or target.read_text() != text:
                stale.append(path)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
    for path in stale:
        print(f"ir-effects: {path} differs from tools/ir-effects.table; "
              "edit the table and run python3 tools/ir-effects.py", file=sys.stderr)
    if not stale:
        print(f"ok ir-effects: {', '.join(outputs)} {'match' if args.check else 'generated from'} the table")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
