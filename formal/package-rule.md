# Checked package rule for one owned generic family

## Judgment

The single checker admits an owner template at abstract T:Owned. Owned means
sized, no reference leaves, no must-consume obligation; client-defined Drop
and cleanup effects are permitted. Ordinary sized owning capability leaves are
allowed; references, guards, unsized types, callable values and dyn values are
outside this first slice. Recursive aggregates must satisfy the same constraints.
T is affine and opaque even to the owner.
The sealed family has one private T field, is affine and has no custom Drop.
Its brand (owner principal, family key) lies outside the parameter quantifier.
Each application also binds its actual type. Reexports preserve this brand;
distinct families of the same owner do not unify.

```
P; T:Owned |- B : S
Gamma contains authenticated (P,F,operation,T,R,B,S)
Gamma |- A : Owned
sigma(T)=A; sigma(R)=F(A)
Gamma |- C corresponds to sigma(B,S)
-----------------------------------
Gamma |- instance(C) : sigma(S)
```

Correspondence binds signature, locals, instructions, literals, places, type
map, contracts and return origins. The untrusted producer specializes the
abstract transfer schedule directly, retaining move reads and exact cleanup
rows even for a Copy actual. No read-mode or cleanup equivalence is assumed.
Every nonparameter type definition is checked after substitution: primitives
map to their canonical slots, scalar auxiliaries retain their definitions, and
the concrete family retains its sealed, affine, one-field shape and no custom
Drop. One application cannot occupy two nominal slots. Non-Copy duplication
is refused. Copy plus a custom destructor is refused by the ordinary structural
checker before package binding, including on warm replay. Cleanup selects actual
destructors and effects. Only certified
operation frames get the owner's family privilege. Client and destructor
bodies retain their own principals.

The first slice admits closed make/take bodies with scalar auxiliaries and
ordinary control/cleanup. It refuses calls, witnesses, reference operations,
parameter construction/inspection and representation-dependent intrinsics.
The explicit callee and loan graphs are empty; concrete cleanup may call the
actual type's admitted destructor under its own principal. Ordinary ownership checking
establishes abstract transfers; concrete ownership/effect guards complement
correspondence. No abstract trap stub is evidence of an implemented method.

## IR and unit API delta

A typed package envelope extends checked unit IR around its monomorphic
Program projections. The existing .lkjir rows describe those projections.
Raw controls parse them and pass untrusted descriptors to the same kernel.
An empty nominal is a parameter only inside a validated descriptor.

```
PackageTemplate {
 family:String, operation:String, parameter:usize,
 representation:usize, function:usize, program:Program
}
PackageInstance {
 provider:String, family:String, operation:String,
 argument:usize, representation:usize, function:usize,
 types:Vec<usize>
}
```

Template slots index its self-contained Program; instance slots index the
consumer. The types vector maps every template type. Provider selects an
authenticated immediate interface; the original principal comes only from
its admitted Package. An interface exposes packages as `{ owner, template }`.
All operations with a shared brand agree on its representation and constraint.

`check_unit_with_packages` takes name, input, program, imports, function_exports,
type_exports, templates, instances, package_exports, previous. package_exports
is an array of stable operation keys explicitly exported or forwarded.
Existing unit APIs provide empty package metadata. Concrete application seals
preserve the family key and actual type through import and projection.

## Reuse and execution

Stored encoding authenticates complete template bodies. Public/link identity
includes family and operation contracts, excluding private template bodies.
The operation contract includes a syntactic cleanup(T) upper bound whenever
a typed Drop or DropIf row can clean the parameter or its family shell. The
consumer semantic key binds that contract, actual Copy/Drop/cleanup facts and
all ordinary client rows; full concrete effects are derived afresh.
Every instance admission, including semantic reuse, freshly checks its
correspondence to the selected admitted template. Only certified instance
bodies can be erased from the consumer semantic key; contracts and ordinary
client rows remain. Copy, Drop, cleanup and effect facts remain bound. The
native key retains actual specialized code and fresh concrete layouts.

A private template edit must preserve client body admission, re-emit changed
code and agree with a same-path empty-store build. The independent interpreter
selects certified operation principals and an exact concrete family application
per operation frame. That frame may access only its designated family, even
when another family's owner is the same, and may not inspect an unsealed actual
T. Direct calls, indirect calls, cleanup and reentry select the callee's own
frame metadata; returning restores the caller by construction. Whole-value
structural cleanup needs no representation privilege. Native code remains the ordinary
trusted backend's output from admitted concrete IR.

## Proof and falsifiers

Lean decodes the control rows and descriptors and proves family isolation and
affine/Copy/Drop transfer for the bounded straight-line scalar/record fragment.
Its single-payload machine proves conservation, no double consumption and no
destruction of a normally returned payload. General CFG/scalar behavior, full
effect analysis and production parser/comparator refinement remain outside
that theorem; fresh ordinary checker guards cover the broader production rule. Only propext and Quot.sound are
permitted axioms. Production decoder/comparator correspondence, authentication
and digest collision resistance, general checker rules and the execution
engines remain explicit trust obligations. This is not a universal native
refinement theorem or an arbitrary behavioral law.

Refusal controls target foreign construction/projection/matching, forged
family provenance, one changed instruction, non-Copy double use and merging
two family brands. Positives cover client Copy/Drop, a third instantiator,
facade reexport and both engines. Stale warm code falsifies the implementation.

The source driver currently requests package instances from imported packages.
Mixing a concrete owner-local factory export with a consumer package instance of
the same application is not qualified: the ordinary owner-local seal can conflict
with the family application seal, producing a conservative refusal. Unifying
those producer requests is a later interoperability step; it grants no extra
representation authority.

Default trait methods on client types are unsupported today. The same future
judgment would bind selected client methods/callbacks while preserving their
principals. This first slice's empty callee graph does not claim that extension.
Library-scale families, constrained calls/loans and unspecialized execution
are subsequent slices.
