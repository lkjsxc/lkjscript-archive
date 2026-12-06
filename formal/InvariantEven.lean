import SealedInvariants
import SealedEven

namespace Lkj.Sealed.Invariant.EvenIR

/-- Semantics of the signed i64 addition row in the recognized bodies. Check
    the mathematical sum before publishing its machine-word result. -/
def add (a b : Word) : Option Word :=
  let n := a.toInt + b.toInt
  if -(2^63 : Int) ≤ n ∧ n < 2^63 then some (a + b) else none

theorem addSelf (x : Word) : add x x = (Even.contract api).make x := by
  have twice : x.toInt + x.toInt = 2 * x.toInt := by omega
  simp only [add, twice, Even.contract, Even.fits, Even.double]

structure Pair where
  half : Word
  spare : Word
  deriving DecidableEq, Repr

inductive Source
  | input
  | int (w : Word)
  deriving DecidableEq, Repr

def Source.eval : Source → Word → Word
  | .input, x => x
  | .int w, _ => w

/-- Only the straight-line row shapes decoded by InvariantEvenInput.
    The first two execute a checked addition before the struct row. -/
inductive Factory
  | value
  | checkedPair (first : Source)
  | literalPair (spare : Word)
  deriving DecidableEq, Repr

def Factory.Physical : Factory → Type
  | .value => Word
  | .checkedPair _ | .literalPair _ => Pair

def Factory.make : (f : Factory) → Word → Option f.Physical
  | .value, x => add x x
  | .checkedPair first, x => (add x x).map (fun w => ⟨first.eval x, w⟩)
  | .literalPair spare, x => some ⟨x, spare⟩

def Pair.valid (s : Pair) : Prop := Even.fits s.half ∧ s.spare = Even.double s.half

def Factory.valid : (f : Factory) → f.Physical → Prop
  | .value, _ => True
  | .checkedPair _, s | .literalPair _, s => s.valid

def Factory.field : (f : Factory) → f.Physical → Nat → Option Word
  | .value, w, i => [w][i]?
  | .checkedPair _, s, i | .literalPair _, s, i => [s.half, s.spare][i]?

inductive View
  | field (i : Nat)
  | plus (i j : Nat)
  deriving DecidableEq, Repr

def View.run (f : Factory) (s : f.Physical) : View → Option Word
  | .field i => f.field s i
  | .plus i j => do add (← f.field s i) (← f.field s j)

structure Owner where
  factory : Factory
  reader : View
  ghost : View
  deriving DecidableEq, Repr

def surface := Even.before.publicView
def edge : Edge := ⟨Even.app, 0, surface⟩

def Owner.provider (o : Owner) : Provider o.factory.Physical where
  surface := surface
  body := ⟨o.factory.make, fun _ s => o.reader.run o.factory s, fun _ => none⟩
  valid := o.factory.valid
  model s := o.ghost.run o.factory s

def old : Owner := ⟨.value, .field 0, .field 0⟩
def cached (first : Source := .input) : Owner := ⟨.checkedPair first, .plus 0 0, .field 1⟩
def deferred : Owner := ⟨.literalPair 0, .plus 0 0, .field 1⟩
def good := cached .input
abbrev maxSigned : Word := 0x7fffffffffffffff
def broken := cached (.int maxSigned)

theorem oldValid : Evidence old.provider (Even.contract surface) := by
  constructor
  · intro x
    simp only [old, Owner.provider, Factory.make]
    rw [addSelf (api := surface)]
    cases h : (Even.contract surface).make x with
    | none => rfl
    | some w => exact ⟨trivial, w, rfl, rfl⟩
  · intro s _
    exact ⟨s, rfl, fun _ => rfl⟩

theorem goodValid : Evidence good.provider (Even.contract surface) := by
  constructor
  · intro x
    by_cases fits : Even.fits x
    · simp [good, cached, Owner.provider, Factory.make, Source.eval, addSelf (api := surface),
        Even.contract, fits, Factory.valid, Pair.valid, View.run, Factory.field]
    · simp [good, cached, Owner.provider, Factory.make, addSelf (api := surface), Even.contract, fits]
  · intro s valid
    obtain ⟨fits, cachedValue⟩ := valid
    exact ⟨s.spare, rfl, fun _ => by
      change add s.half s.half = some s.spare
      rw [addSelf (api := surface), cachedValue]
      simp [Even.contract, fits]⟩

/-- Even the corrupt provider has the right public factory success domain and
    output word for every input. This check alone misses the invalid half. -/
theorem cachedFactoryMeaning (first : Source) (x : Word) :
    ((cached first).provider.body.make x).bind (cached first).provider.model =
      (Even.contract surface).make x := by
  change ((add x x).map _).bind _ = _
  rw [addSelf (api := surface)]
  cases (Even.contract surface).make x <;> rfl

theorem brokenRefused : ¬ Evidence broken.provider m := by
  intro ev
  -- At input -1 even the modular cache equation holds for the wrong half.
  have inv := establishes ev (x := 0xffffffffffffffff)
    (s := (⟨maxSigned, 0xfffffffffffffffe⟩ : Pair)) (by decide)
  exact (by decide : ¬ Even.fits maxSigned) inv.1

/-- Dropping the predicate leaves the bodies and the public law unchanged.
    At this physically representable pair the cache equals the modular double,
    but the reader overflows. No partial model can repair a failing reader. -/
theorem unrestrictedRefused (decode : Pair → Option Word) :
    ¬ Evidence {good.provider with valid := fun _ => True, model := decode} m := by
  intro ev
  let s : Pair := ⟨0x8000000000000000, 0⟩
  obtain ⟨w, _, read⟩ := ev.observe s trivial
  have wrong : good.provider.body.read .left s = none := by decide
  exact Option.noConfusion (wrong.symm.trans (read .left))

/-- The second invariant conjunct matters independently of the range check. -/
theorem rangeAloneRefused :
    ¬ Evidence {good.provider with valid := fun s => Even.fits s.half} m := by
  intro ev
  let s : Pair := ⟨1, 0⟩
  obtain ⟨w, model, read⟩ := ev.observe s (by decide)
  have zero : good.provider.model s = some 0 := by decide
  have two : good.provider.body.read .left s = some 2 := by decide
  exact (by decide : (0 : Word) ≠ 2) (Option.some.inj
    (zero.symm.trans (model.trans ((read .left).symm.trans two))))

/-- A successful struct row cannot implement public constructor failure, even
    if its model also fails. This control uses no reader. -/
theorem deferredRefused (inv : Pair → Prop) (decode : Pair → Option Word) :
    ¬ Evidence {deferred.provider with valid := inv, model := decode} (Even.contract surface) := by
  intro ev
  obtain ⟨_, w, success, _⟩ := ev.make maxSigned
  have failure : (Even.contract surface).make maxSigned = none := by decide
  exact Option.noConfusion (failure.symm.trans success)

theorem install (o : Owner) (ev : Evidence o.provider (Even.contract surface))
    (checked : admit edge edge c = true) : Linked edge edge o.provider Even.contract c :=
  ⟨checked, rfl, ev⟩

theorem allClients (admitted : admit edge edge c = true) :
    run old.provider.body false [] [] c = run good.provider.body false [] [] c :=
  linkedOpacity (install old oldValid admitted) (install good goodValid admitted)

#print axioms addSelf
#print axioms oldValid
#print axioms goodValid
#print axioms allClients
#print axioms cachedFactoryMeaning
theorem rangeEdges :
    (Even.contract surface).make 0x3fffffffffffffff = some 0x7ffffffffffffffe ∧
    (Even.contract surface).make 0x4000000000000000 = none ∧
    (Even.contract surface).make 0xc000000000000000 = some 0x8000000000000000 ∧
    (Even.contract surface).make 0xbfffffffffffffff = none := by decide

theorem failurePrefix : run good.provider.body false [] []
    (.emit (.literal 7) (.make (.literal maxSigned) (.ret (.literal 1)))) = ([7], none) := by decide

#print axioms rangeEdges
#print axioms failurePrefix
#print axioms brokenRefused
#print axioms unrestrictedRefused
#print axioms rangeAloneRefused
#print axioms deferredRefused
end Lkj.Sealed.Invariant.EvenIR
