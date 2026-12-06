import VectorFlow

/-! External closed decoder for the selected vector loop, not a general
    IR parser or certificate serialization. Full rows and numeric site
    identity follow PointBinding's exact-image discipline. Only the
    complete recognized body supplies the projected CFG of VectorFlow. -/
namespace Lkj.VectorBinding
open Input Bundle VectorPoint AllocatorRefinement MovingVec PointFacts

structure PushSite where
  function : Nat
  pc : Nat
  descriptor : Nat
  receiver : Nat
  argument : Nat
  deriving DecidableEq, Repr

def baseSite : PushSite := ⟨0,22,1,15,14⟩
def staleSite : PushSite := ⟨0,29,1,22,21⟩
def loanSite : PushSite := ⟨0,24,1,15,14⟩

/-- This fragment has exactly one non-Copy eight-byte field and one empty
    custom destructor. Recognize the destructor metadata in its original
    section, then use the existing Bundle reader for numeric body order.
    No other directives or functions are silently dropped. -/
def table (rows : List String) : Option Table := do
  let "lkjscript-ir 1" :: rest := rows | none
  let (sources, rest) := rest.span (fun r => (words r).head? == some "source")
  let (types, rest) := rest.span (fun r => (words r).head? == some "type")
  let "destructor 20 1" :: rest := rest | none
  let t ← Bundle.parse (["lkjscript-ir 1"] ++ sources ++ types ++ rest)
  guard (t.bodies.length == 2)
  guard (t.types[20]? == some "type \"Item\" struct move \"value\" 3")
  guard (t.types[21]? == some "type \"&mut t20\" ref mut 20")
  guard (t.types[22]? == some "type \"Vec<t20>\" vec 20")
  guard (t.types[23]? == some "type \"&mut t22\" ref mut 22")
  let header :: self :: unit :: body ← t.bodies[1]? | none
  let ["fn", _, "1", "0"] := words header | none
  guard (localType self == some 21 && localType unit == some 0)
  guard ((← body.mapM opWords) == [["unit","1"],["drop","0"],["return","1"]])
  return t

structure Body where
  types : List Nat
  modes : List String
  ops : List (List String)
  deriving Repr

def bodyAt (rows : List String) (fn : Nat) : Option Body := do
  let t ← table rows
  let header :: rest ← t.bodies[fn]? | none
  let ["fn", _, "0", "3"] := words header | none
  let (locals, code) := rest.span (fun r => (words r).head? == some "local")
  let tys ← locals.mapM localType
  let modes ← locals.mapM (fun r => (words r)[3]?)
  return ⟨tys,modes,← code.mapM opWords⟩

/-- Independently read the site's actual typed operands. The preceding
    borrow must be a whole-place mutable borrow of the vector, not a
    same-typed alias or a projection. -/
def siteAt (rows : List String) (fn pc : Nat) : Option PushSite := do
  let body ← bodyAt rows fn
  let ["intrinsic", dst, "\"vec_push\"", receiver, input] ← body.ops[pc]? | none
  guard (pc > 0)
  let ["borrow", r, "mut", descriptor] ← body.ops[pc-1]? | none
  guard (r == receiver)
  let d ← decimal descriptor.toList
  let r ← decimal receiver.toList
  let a ← decimal input.toList
  let u ← decimal dst.toList
  guard (body.types[d]? == some 22 && body.types[r]? == some 23 &&
    body.types[a]? == some 20 && body.types[u]? == some 0)
  return ⟨fn,pc,d,r,a⟩

def baseTypes : List Nat :=
  [22,22,3,20,23,0,3,3,3,3,3,1,1,3,20,23,0,3,3,3,0,0,0,4,3,3,3,4,3,3]

def staleTypes : List Nat :=
  [22,22,3,20,23,0,24,4,4,4,4,3,3,3,3,3,3,3,1,1,3,20,23,0,4,3,3,3,0,3,3,3,0,0,0,4,3,3,3,4,3,3,3,3]

def modes (n : Nat) (mutable : List Nat) : List String :=
  (List.range n).map (fun i => if mutable.contains i then "mut" else "let")

/-- Authored full operand pattern, including the actual exit and cleanup.
    Source locations are not proof identities. No unsupported op, call,
    extra predecessor, write or unmodeled loan can be ignored. -/
def baseOps : List (List String) := (splitChar '\n' r#"intrinsic 0 "vec_new"
assign 0 1
int 2 0
struct 3 2
borrow 4 mut 1
intrinsic 5 "vec_push" 4 3
drop 5
int 6 1
assign 6 7
loop
read 8 copy 7
int 9 6
read 10 copy 9
binary 11 "<" 8 10
drop 9
unary 12 "!" 11
if 12
break
end
read 13 copy 7
struct 14 13
borrow 15 mut 1
intrinsic 16 "vec_push" 15 14
drop 16
int 17 1
read 18 copy 7
binary 19 "+" 18 17
assign 19 7
unit 20
drop 20
unit 21
drop 21
continue
end
unit 22
drop 22
int 23 4
read 24 copy 1 index 23 field 0
int 25 10
binary 26 "*" 24 25
int 27 5
read 28 copy 1 index 27 field 0
binary 29 "+" 26 28
drop 27
drop 23
drop 7
drop 1
return 29"#).map words

/-- Negative control is decoded in full, not refused only because its
    image bytes differ. It captures a length-derived index before the loop
    and reads through that retained slot after every push. -/
def staleOps : List (List String) := (splitChar '\n' r#"intrinsic 0 "vec_new"
assign 0 1
int 2 0
struct 3 2
borrow 4 mut 1
intrinsic 5 "vec_push" 4 3
drop 5
borrow 6 shared 1
intrinsic 7 "vec_len" 6
int 8 1
binary 9 "-" 7 8
assign 9 10
int 11 0
assign 11 12
int 13 1
assign 13 14
loop
read 15 copy 14
int 16 6
read 17 copy 16
binary 18 "<" 15 17
drop 16
unary 19 "!" 18
if 19
break
end
read 20 copy 14
struct 21 20
borrow 22 mut 1
intrinsic 23 "vec_push" 22 21
drop 23
read 24 copy 10
read 25 copy 1 index 24 field 0
read 26 copy 12
binary 27 "+" 26 25
assign 27 12
unit 28
drop 28
drop 24
int 29 1
read 30 copy 14
binary 31 "+" 30 29
assign 31 14
unit 32
drop 32
unit 33
drop 33
continue
end
unit 34
drop 34
int 35 4
read 36 copy 1 index 35 field 0
int 37 10
binary 38 "*" 36 37
int 39 5
read 40 copy 1 index 39 field 0
binary 41 "+" 38 40
read 42 copy 12
binary 43 "+" 41 42
drop 39
drop 35
drop 14
drop 12
drop 10
drop 1
return 43"#).map words

def loanOps : List (List String) :=
  baseOps.take 21 ++ [["int","30","0"],["borrow","31","shared","1","index","30"]] ++
  (baseOps.drop 21).take 2 ++ [["read","32","copy","31","deref","field","0"],
    ["drop","32"],["drop","31"],["drop","30"]] ++ baseOps.drop 23

inductive Shape where
  | clean
  | retainedIndex (lengthPC indexSlot readPC : Nat)
  | sharedLoan (borrowPC holder readPC : Nat)
  deriving DecidableEq, Repr

/-- Classification verifies complete typed bodies and independently recovers
    each specimen's own numeric push site. The loan specimen is deliberately
    unadmitted raw IR; parsing it confers no admission. -/
def classify (rows : List String) (site : PushSite) : Option Shape := do
  let s ← siteAt rows site.function site.pc
  guard (s == site)
  let t ← table rows
  let b ← bodyAt rows site.function
  if site == baseSite && t.types.length == 24 &&
      b.types == baseTypes && b.modes == modes 30 [1,7] && b.ops == baseOps then
    return .clean
  else if site == staleSite && t.types.length == 25 &&
      t.types[24]? == some "type \"&t22\" ref shared 22" &&
      b.types == staleTypes && b.modes == modes 44 [1,12,14] && b.ops == staleOps then
    return .retainedIndex 8 10 32
  else if site == loanSite && t.types.length == 25 &&
      t.types[24]? == some "type \"&t20\" ref shared 20" &&
      b.types == baseTypes ++ [4,24,3] && b.modes == modes 33 [1,7] && b.ops == loanOps then
    return .sharedLoan 22 31 25
  else none

/-- In-memory experimental witness: not a production certificate format.
    Runtime source is part of the binding because the selected program IR
    by itself is identical under the good and P7 runtime overrides. -/
structure Binding where
  rows : List String
  site : PushSite
  runtime : List String
  native : NativeText

def bind (cert : Binding) (rows : List String) (site : PushSite)
    (runtime : List String) (text : NativeText) : Bool :=
  decide (cert.rows = rows ∧ cert.site = site ∧ cert.runtime = runtime ∧ cert.native = text) &&
  decide (classify rows site = some .clean ∧ decode runtime = some good) &&
  nativeRecognized text

theorem bound (cert : Binding) (rows : List String) (site : PushSite)
    (runtime : List String) (text : NativeText) (ok : bind cert rows site runtime text = true) :
    cert.rows = rows ∧ cert.site = site ∧ cert.runtime = runtime ∧ cert.native = text ∧
    classify rows site = some .clean ∧ decode runtime = some good ∧ nativeRecognized text = true := by
  unfold bind at ok
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨(of_decide_eq_true a).1,(of_decide_eq_true a).2.1,(of_decide_eq_true a).2.2.1,
    (of_decide_eq_true a).2.2.2,(of_decide_eq_true b).1,(of_decide_eq_true b).2,c⟩

theorem clean_site {rows : List String} {site : PushSite}
    (h : classify rows site = some .clean) : site = baseSite := by
  by_cases same : site = baseSite
  · exact same
  · cases hs : siteAt rows site.function site.pc with
    | none => simp [classify,hs] at h
    | some st =>
      cases ht : table rows with
      | none => simp [classify,hs,ht] at h
      | some t =>
        cases hb : bodyAt rows site.function with
        | none => simp [classify,hs,ht,hb] at h
        | some b =>
          by_cases ss : st = site
          · simp [classify,hs,ht,hb,same,ss] at h
            split at h <;> try contradiction
            split at h <;> contradiction
          · simp [classify,hs,ht,hb,ss,guard] at h
            change none = some Shape.clean at h
            contradiction

/-- The returned theorem is about the exact numeric intrinsic and complete
    selected image. The host and projection laws remain visible premises.
    No supplied WellFormed, Valid, Exclusive, extent or prefix hypothesis. -/
theorem bound_point (cert : Binding) (rows : List String) (site : PushSite)
    (runtime : List String) (text : NativeText) (ok : bind cert rows site runtime text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s : Frame} (path : Reach Start (Edge runtime text host ops) site.pc s) :
    site = baseSite ∧ s.origin = site.descriptor ∧ s.receiver = some site.receiver ∧
    ∃ a b, DescriptorValid s.heap s.desc a b ∧ b.cells = List.range s.counter ∧
      WellFormed s.heap ∧ Valid ⟨s.heap.payload,ghost s⟩ ∧
      Exclusive (ghost s) s.desc.pointer.epoch ∧ (ghost s).pending = [s.counter] := by
  obtain ⟨_,_,_,_,shape,decoded,recognized⟩ := bound cert rows site runtime text ok
  have id := clean_site shape
  rw [id] at path ⊢
  have hp : Reach Start (Edge runtime text host ops) pushPC s := path
  have h := at_push decoded recognized hlaws nlaws hp
  exact ⟨rfl,h.1.origin,h.2.1.1,at_push_hypotheses decoded recognized hlaws nlaws hp⟩

/-- Compose the exact-image check with formal6 itself, not merely a
    predicate assertion about the selected instruction. -/
theorem bound_full (cert : Binding) (rows : List String) (site : PushSite)
    (runtime : List String) (text : NativeText) (ok : bind cert rows site runtime text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s : Frame} (path : Reach Start (Edge runtime text host ops) site.pc s)
    (full : s.desc.length = s.desc.capacity) (choice : Choice) (base : Nat)
    (place : PlacementAt s choice base) :
    ∃ out, boundNativePush runtime text host ops s.heap s.desc s.counter choice base = some out ∧
      PushLaw s.heap s.desc (ghost s) s.counter [] choice out ∧
      match out with
      | .trapped t d => t = s.heap ∧ d = s.desc ∧ choice = .refuse
      | .pushed t d => Live (published s t d) (s.counter+1) ∧
          retired s (published s t d) ∧ choice ≠ .refuse := by
  obtain ⟨_,_,_,_,shape,decoded,recognized⟩ := bound cert rows site runtime text ok
  rw [clean_site shape] at path
  exact actual_full decoded recognized hlaws nlaws path full choice base place

#print axioms bound
#print axioms clean_site
#print axioms bound_point
#print axioms bound_full
end Lkj.VectorBinding
