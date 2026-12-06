import PointRead

/-! Opt-in external binding: full selected text, numeric function and instruction,
    and the descriptor/index operands observed by the proven loop. No source
    location or production query is a proof identity. -/
namespace Lkj.PointBinding
open Bounds PointFacts

structure Site where
  function : Nat
  pc : Nat
  descriptor : Nat
  index : Nat
  deriving DecidableEq, Repr

structure Certificate where
  rows : List String
  site : Site

/-- Projection is exactly one dereference followed by one index, as checked by
    parseLoop's readOperands. Descriptor identity is the live slot, not a name
    or an assumed allocation identity. -/
def siteMatches (p : Loop) (site : Site) : Prop :=
  p.access = site.pc ∧ p.slice = site.descriptor ∧ p.idx = site.index
instance (p : Loop) (site : Site) : Decidable (siteMatches p site) := by
  unfold siteMatches; infer_instance

/-- Compare the complete image, rather than trusting an unchecked digest.
    The caller still has to quote the exact final checked file. -/
def bind (cert : Certificate) (rows : List String) (site : Site) : Bool :=
  decide (cert.rows = rows ∧ cert.site = site) &&
  match parseLoop rows site.function with
  | none => false
  | some p => decide (siteMatches p site ∧ Cert p)

theorem bound (cert : Certificate) (rows : List String) (site : Site)
    (h : bind cert rows site = true) :
    cert.rows = rows ∧ cert.site = site ∧
    ∃ p, parseLoop rows site.function = some p ∧ siteMatches p site ∧ Cert p := by
  unfold bind at h
  have both := Bool.and_eq_true_iff.mp h
  have equal : cert.rows = rows ∧ cert.site = site := of_decide_eq_true both.1
  cases hp : parseLoop rows site.function with
  | none => simp [hp] at both
  | some p =>
    have ok : siteMatches p site ∧ Cert p := of_decide_eq_true (by simpa [hp] using both.2)
    exact ⟨equal.1, equal.2, p, rfl, ok.1, ok.2⟩

/-- The result names the actual descriptor and index from the binding, even
    on repeated visits. The exact same backing operation is still performed. -/
theorem bound_read (cert : Certificate) (rows : List String) (site : Site)
    (h : bind cert rows site = true) :
    ∃ p, parseLoop rows site.function = some p ∧ siteMatches p site ∧
      ∀ (s : Store PointRead.Address), Reach (SlotStart p) (SlotEdge p) site.pc s →
        ∀ (a : PointRead.Address) (extent k : Word),
          s site.descriptor = some (.slice a extent) → s site.index = some (.word k) →
          ∀ heap now, PointRead.checkedRead heap now a extent k = PointRead.backingRead heap now a k := by
  obtain ⟨_, _, p, hp, m, c⟩ := bound cert rows site h
  have checked : checkAt rows site.function site.pc = true := by
    simp [checkAt, hp, m.1, c]
  obtain ⟨q,hq,_,agreement⟩ := PointRead.file_read_agreement rows site.function site.pc checked
  have eq : p = q := Option.some.inj (hp.symm.trans hq)
  subst q
  refine ⟨p,hp,m,?_⟩
  intro s visit a extent k d i heap now
  exact agreement s visit a extent k (by simpa [m.2.1] using d) (by simpa [m.2.2] using i) heap now

#print axioms bound
#print axioms bound_read
end Lkj.PointBinding
