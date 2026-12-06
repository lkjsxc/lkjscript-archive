import VectorPoint

namespace Lkj.VectorPoint
open MovingVec AllocatorRefinement PointFacts

/-! The selected CFG is recognized separately. These are zero-based
    instruction ordinals in that CFG; 48 denotes the terminal failure cut
    outside the function, not a resumable instruction. The seed, guard and
    backedge compress only their fully recognized straight-line blocks. -/
def headPC : Nat := 10
def pushPC : Nat := 22
def successPC : Nat := 23
def exitPC : Nat := 34
def failurePC : Nat := 48

def Start (pc : Nat) (s : Frame) : Prop :=
  pc = headPC ∧ ∃ base, InitialPlacement base ∧ s = seed base

def back (s : Frame) : Frame := {s with counter := s.counter+1}
def trapped (s : Frame) (h : Heap) (d : Descriptor) : Frame := {s with heap := h,desc := d}

/-- No premise is a point invariant. Host address placement is required
    only for the full branch. The successful intrinsic and failure cut
    have different targets; only normal continuation can reach the backedge. -/
inductive Edge (runtime : List String) (text : NativeText) (host : Host) (ops : NativeOps) :
    Nat → Frame → Nat → Frame → Prop
  | guard (s : Frame) (test : s.counter < 6) :
      Edge runtime text host ops headPC s pushPC (arm s)
  | leave (s : Frame) (test : ¬ s.counter < 6) :
      Edge runtime text host ops headPC s exitPC s
  | push (s : Frame) (h : Heap) (d : Descriptor) (choice : Choice) (base : Nat)
      (place : s.desc.length = s.desc.capacity → PlacementAt s choice base)
      (run : boundNativePush runtime text host ops s.heap s.desc s.counter choice base =
        some (.pushed h d)) :
      Edge runtime text host ops pushPC s successPC (published s h d)
  | fail (s : Frame) (h : Heap) (d : Descriptor) (choice : Choice) (base : Nat)
      (place : s.desc.length = s.desc.capacity → PlacementAt s choice base)
      (run : boundNativePush runtime text host ops s.heap s.desc s.counter choice base =
        some (.trapped h d)) :
      Edge runtime text host ops pushPC s failurePC (trapped s h d)
  | again (s : Frame) :
      Edge runtime text host ops successPC s headPC (back s)

def Inv (pc : Nat) (s : Frame) : Prop :=
  match pc with
  | 10 => Live s s.counter ∧ Idle s
  | 22 => Live s s.counter ∧ Armed s ∧ s.counter < 6
  | 23 => Live s (s.counter+1) ∧ Idle s ∧ s.counter < 6
  | 34 => Live s s.counter ∧ Idle s ∧ s.counter = 6
  | 48 => Live s s.counter ∧ Armed s ∧ s.counter = 4
  | _ => False

def OutcomeLaw (s : Frame) : PushResult → Prop
  | .pushed h d =>
    Live (published s h d) (s.counter+1) ∧
    (s.desc.length = s.desc.capacity → retired s (published s h d)) ∧
    (s.desc.length ≠ s.desc.capacity → d.pointer = s.desc.pointer)
  | .trapped h d => h = s.heap ∧ d = s.desc ∧ s.counter = 4

theorem push_outcome {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s : Frame} (live : Live s s.counter) (armed : Armed s) (test : s.counter < 6)
    (choice : Choice) (base : Nat)
    (place : s.desc.length = s.desc.capacity → PlacementAt s choice base) :
    ∃ out, boundNativePush runtime text host ops s.heap s.desc s.counter choice base = some out ∧
      OutcomeLaw s out := by
  by_cases full : s.desc.length = s.desc.capacity
  · obtain ⟨out,ran,_,law⟩ := full_transition live armed test full decoded recognized hlaws nlaws
      choice base (place full)
    refine ⟨out,ran,?_⟩
    cases out with
    | trapped h d =>
      exact ⟨law.1,law.2.1,full_count live test full⟩
    | pushed h d =>
      exact ⟨law.1,fun _ => law.2.1,fun hn => False.elim (hn full)⟩
  · obtain ⟨h,d,ran,liv,ptr⟩ := nonfull live test full decoded recognized nlaws choice base
    exact ⟨.pushed h d,ran,liv,fun hf => False.elim (full hf),fun _ => ptr⟩

/-- The induction is over formal3's Reach, not a trace sampled from an
    executable. Each case checks the entire incoming edge. -/
theorem loop_invariant {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops) :
    ∀ pc, Holds Start (Edge runtime text host ops) pc (Inv pc) := by
  apply PointFacts.invariant
  · intro p s entry
    obtain ⟨hp,b,place,hs⟩ := entry
    subst p; subst s
    exact ⟨seed_live b place,rfl,rfl⟩
  · intro p s q t _ old edge
    cases edge with
    | guard s test =>
      exact ⟨arm_live old.1, ⟨rfl,rfl⟩,test⟩
    | leave s test =>
      have bound := old.1.bounded
      exact ⟨old.1,old.2,by omega⟩
    | push s h d choice base place ran =>
      obtain ⟨out,exec,law⟩ :=
        push_outcome decoded recognized hlaws nlaws old.1 old.2.1 old.2.2 choice base place
      rw [ran] at exec
      cases exec
      exact ⟨law.1,⟨rfl,rfl⟩,old.2.2⟩
    | fail s h d choice base place ran =>
      obtain ⟨out,exec,law⟩ :=
        push_outcome decoded recognized hlaws nlaws old.1 old.2.1 old.2.2 choice base place
      rw [ran] at exec
      cases exec
      obtain ⟨rfl,rfl,n4⟩ := law
      exact ⟨old.1,old.2.1,n4⟩
    | again s =>
      exact ⟨counter_live old.1,old.2.1⟩

theorem at_push {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s : Frame} (path : Reach Start (Edge runtime text host ops) pushPC s) :
    Live s s.counter ∧ Armed s ∧ s.counter < 6 :=
  loop_invariant decoded recognized hlaws nlaws pushPC s path

/-- The formal6 premises now follow at every incoming edge of the actual
    push, not only the first visit. Full growth is one of those visits. -/
theorem at_push_hypotheses {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s : Frame} (path : Reach Start (Edge runtime text host ops) pushPC s) :
    ∃ a b, DescriptorValid s.heap s.desc a b ∧
      b.cells = List.range s.counter ∧
      WellFormed s.heap ∧ Valid ⟨s.heap.payload, ghost s⟩ ∧
      Exclusive (ghost s) s.desc.pointer.epoch ∧ (ghost s).pending = [s.counter] := by
  have h := at_push decoded recognized hlaws nlaws path
  obtain ⟨a,b,dv,he,_,wf,gv,ex,pending⟩ := hypotheses h.1 h.2.1
  exact ⟨a,b,dv,he,wf,gv,ex,pending⟩

theorem actual_full {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s : Frame} (path : Reach Start (Edge runtime text host ops) pushPC s)
    (full : s.desc.length = s.desc.capacity) (choice : Choice) (base : Nat)
    (place : PlacementAt s choice base) :
    ∃ out, boundNativePush runtime text host ops s.heap s.desc s.counter choice base = some out ∧
      PushLaw s.heap s.desc (ghost s) s.counter [] choice out ∧
      match out with
      | .trapped t d => t = s.heap ∧ d = s.desc ∧ choice = .refuse
      | .pushed t d => Live (published s t d) (s.counter+1) ∧
          retired s (published s t d) ∧ choice ≠ .refuse := by
  have h := at_push decoded recognized hlaws nlaws path
  exact full_transition h.1 h.2.1 h.2.2 full decoded recognized hlaws nlaws choice base place

/-- Actual full-push success ends *all* observations of the old epoch,
    even if the old local or a numerical index remains the same. -/
theorem success_retires {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s t : Frame} (path : Reach Start (Edge runtime text host ops) pushPC s)
    (edge : Edge runtime text host ops pushPC s successPC t)
    (full : s.desc.length = s.desc.capacity) :
    retired s t ∧ ∀ f, f.ptr.epoch = s.desc.pointer.epoch → ¬ Current f t := by
  have h := at_push decoded recognized hlaws nlaws path
  cases edge with
  | push _ hh d choice base place ran =>
    obtain ⟨out,ran',law⟩ :=
      push_outcome decoded recognized hlaws nlaws h.1 h.2.1 h.2.2 choice base place
    rw [ran] at ran'
    cases ran'
    exact ⟨law.2.1 full,fun f => retired_no_fact (law.2.1 full) f⟩

/-- Terminal failure keeps the old descriptor/heap projection but never
    supplies a successful continuation or initialized length + 1. -/
theorem failure_no_edge {runtime : List String} {text : NativeText}
    {host : Host} {ops : NativeOps} {s t : Frame} {q : Nat} :
    ¬ Edge runtime text host ops failurePC s q t := by
  intro e
  cases e

theorem failure_not_success {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s : Frame} (path : Reach Start (Edge runtime text host ops) failurePC s) :
    s.desc.length = 4 ∧ ¬ Live s (s.counter+1) := by
  have h : Inv failurePC s := loop_invariant decoded recognized hlaws nlaws failurePC s path
  have eq : s.desc.length = 4 := h.1.length.trans h.2.2
  refine ⟨eq,?_⟩
  intro wrong
  have len := wrong.length
  have n := h.2.2
  omega

theorem loan_blocks {s : Frame} (loan : Loan) (present : s.sharedLoan = some loan) :
    ¬ Exclusive (ghost s) s.desc.pointer.epoch := by
  intro h
  simp [Exclusive,ghost,present] at h

/-- At the success point, ownership is already transferred: the counter
    increment is not required to make the new initialized prefix valid. -/
theorem success_ownership {runtime : List String} {text : NativeText}
    (decoded : decode runtime = some good) (recognized : nativeRecognized text = true)
    {host : Host} {ops : NativeOps} (hlaws : HostLaws host) (nlaws : NativeLaws ops)
    {s t : Frame} (path : Reach Start (Edge runtime text host ops) pushPC s)
    (edge : Edge runtime text host ops pushPC s successPC t) :
    Valid ⟨t.heap.payload,ghost t⟩ ∧ Exclusive (ghost t) t.desc.pointer.epoch ∧
      (ghost t).cells = (ghost s).cells ++ [s.counter] ∧
      (ghost t).inventory = (ghost s).inventory ∧
      (ghost t).pending = [] ∧ (ghost t).dropped = (ghost s).dropped := by
  have old := at_push decoded recognized hlaws nlaws path
  have new : Inv successPC t :=
    loop_invariant decoded recognized hlaws nlaws successPC t (.step path edge)
  obtain ⟨a,b,dv,he,_⟩ := new.1.backing
  have sameCounter : t.counter = s.counter := by cases edge; rfl
  have cells : (ghost t).cells = (ghost s).cells ++ [s.counter] := by
    simp [ghost,new.1.length,old.1.length,sameCounter,List.range_succ]
  have inv : (ghost t).inventory = (ghost s).inventory := by
    simp [Ghost.inventory,ghost,new.1.length,old.1.length,sameCounter,new.2.1.2,old.2.1.2,List.range_succ]
  obtain ⟨_,_,_,_,_,_,valid,_,_⟩ := hypotheses old.1 old.2.1
  refine ⟨⟨⟨new.1.heap.fresh,b,dv.backing,by simpa [ghost,new.1.length] using he,?_⟩,
    by rw [inv]; exact valid.unique,?_⟩,⟨rfl,new.1.noShared⟩,cells,inv,?_,rfl⟩
  · exact (new.1.heap.metadata _ _ _ dv.header dv.backing).2.2.2.2.2.2
  · intro l hl
    simp [ghost,new.1.noShared] at hl
  · simp [ghost,new.2.1.2]

#print axioms push_outcome
#print axioms success_ownership
#print axioms loop_invariant
#print axioms at_push_hypotheses
#print axioms actual_full
#print axioms success_retires
#print axioms failure_no_edge
#print axioms failure_not_success
#print axioms loan_blocks
end Lkj.VectorPoint
