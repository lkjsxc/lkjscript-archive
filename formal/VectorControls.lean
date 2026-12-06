import VectorInputs
import BaseIR
import StaleIR
import LoanIR

/-! Every positive/refusal proof below reduces in the kernel. The actual
    selected IR and source snippets are fresh inputs, not supplied flags. -/
namespace Lkj.VectorBinding.Controls
open MovingVec AllocatorRefinement VectorPoint PointFacts VectorInputs

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def clean : Binding := ⟨BaseIR.rows,baseSite,baseline,text⟩
def stale : Binding := ⟨StaleIR.rows,staleSite,baseline,text⟩
def loan : Binding := ⟨LoanIR.rows,loanSite,baseline,text⟩
def mutant : Binding := ⟨BaseIR.rows,baseSite,p7Source,text⟩

theorem clean_shape : classify BaseIR.rows baseSite = some .clean := by decide
theorem stale_shape : classify StaleIR.rows staleSite = some (.retainedIndex 8 10 32) := by decide
theorem loan_shape : classify LoanIR.rows loanSite = some (.sharedLoan 22 31 25) := by decide
theorem decoded : decode baseline = some good := by decide
theorem decodedP7 : decode p7Source = some p7 := by decide
theorem recognized : nativeRecognized text = true := by decide

theorem verified : bind clean BaseIR.rows baseSite baseline text = true := by decide
def exact_point := @bound_point clean BaseIR.rows baseSite baseline text verified referenceHost referenceNative

theorem own_stale_refused : bind stale StaleIR.rows staleSite baseline text = false := by decide
theorem own_loan_refused : bind loan LoanIR.rows loanSite baseline text = false := by decide
theorem own_p7_refused : bind mutant BaseIR.rows baseSite p7Source text = false := by decide
example : bind clean StaleIR.rows staleSite baseline text = false := by decide
example : bind clean BaseIR.rows baseSite p7Source text = false := by decide
example : bind ⟨BaseIR.rows,baseSite,refusalSource,text⟩ BaseIR.rows baseSite refusalSource text = false := by decide
example : bind clean BaseIR.rows {baseSite with function := 1} baseline text = false := by decide
example : bind clean BaseIR.rows {baseSite with pc := 5} baseline text = false := by decide
example : bind clean BaseIR.rows {baseSite with descriptor := 0} baseline text = false := by decide
example : bind clean BaseIR.rows {baseSite with receiver := 4} baseline text = false := by decide
example : bind clean BaseIR.rows {baseSite with argument := 3} baseline text = false := by decide
-- The earlier valid seed push is a different numeric site, even with new metadata.
def seedSite : PushSite := ⟨0,5,1,4,3⟩
example : siteAt BaseIR.rows 0 5 = some seedSite := by decide
example : bind ⟨BaseIR.rows,seedSite,baseline,text⟩ BaseIR.rows seedSite baseline text = false := by decide
-- A byte outside the semantic pattern is still an exact-image change.
def editedRows : List String :=
  BaseIR.rows.set 1 "source \"other.lkj\""
example : classify editedRows baseSite = some .clean := by decide
example : bind clean editedRows baseSite baseline text = false := by decide
example : bind ⟨editedRows,baseSite,baseline,text⟩ editedRows baseSite baseline text = true := by decide

/-- Reachability controls use actual evaluated native schedules and the
    predecessor's Reach constructors, not an assumed full state. The base
    and P7 schedules agree on the first three non-full loop iterations. -/
def s1 : Frame := seed 4096
def smallAfter (s : Frame) : Frame :=
  published (arm s) (s.heap.setPayload s.desc.pointer.epoch ⟨32,List.range (s.counter+1)⟩)
    {s.desc with length := s.desc.length+1}
def s2 : Frame := back (smallAfter s1)
def s3 : Frame := back (smallAfter s2)
def s4 : Frame := back (smallAfter s3)

abbrev Path (runtime : List String) := Reach Start (Edge runtime text referenceHost referenceNative)

theorem first (runtime : List String) : Path runtime pushPC (arm s1) :=
  .step (.entry ⟨rfl,4096,by unfold InitialPlacement; decide,rfl⟩) (.guard _ (by decide))

theorem small_visit {runtime : List String} {s : Frame}
    (path : Path runtime pushPC (arm s))
    (room : (arm s).desc.length ≠ (arm s).desc.capacity)
    (ran : boundNativePush runtime text referenceHost referenceNative
      s.heap s.desc s.counter .move 8192 =
      some (.pushed (smallAfter s).heap (smallAfter s).desc))
    (test : (back (smallAfter s)).counter < 6) :
    Path runtime pushPC (arm (back (smallAfter s))) := by
  have p : Path runtime successPC (smallAfter s) :=
    .step path (.push _ _ _ .move 8192 (fun full => False.elim (room full)) ran)
  exact .step (.step p (.again _)) (.guard _ test)

theorem visit2 : Path baseline pushPC (arm s2) :=
  small_visit (first baseline) (by decide) (by decide) (by decide)
theorem visit3 : Path baseline pushPC (arm s3) :=
  small_visit visit2 (by decide) (by decide) (by decide)
theorem visit4 : Path baseline pushPC (arm s4) :=
  small_visit visit3 (by decide) (by decide) (by decide)

theorem p7_visit2 : Path p7Source pushPC (arm s2) :=
  small_visit (first p7Source) (by decide) (by decide) (by decide)
theorem p7_visit3 : Path p7Source pushPC (arm s3) :=
  small_visit p7_visit2 (by decide) (by decide) (by decide)
theorem p7_visit4 : Path p7Source pushPC (arm s4) :=
  small_visit p7_visit3 (by decide) (by decide) (by decide)

def fullAfter : Frame :=
  published (arm s4)
    ((pooledFinal s4.heap 0 8192 2 (List.range 4)).setPayload 1 ⟨64,List.range 5⟩)
    ⟨⟨8208,1⟩,5,8⟩
def s5 : Frame := back fullAfter

theorem movePlace : PlacementAt (arm s4) .move 8192 := by
  intro a b ha hb k hk _ _
  change some (newHeader 4096 1) = some a at ha
  change some (Block.mk 32 (List.range 4)) = some b at hb
  cases ha; cases hb
  have k2 : sourceClass 64 = some 2 := by decide
  change sourceClass 64 = some k at hk
  rw [k2] at hk; cases hk
  change Placement (arm s4).heap 0 8192 64 false ∧ 8192 ≠ 4096
  refine ⟨⟨by decide,by decide,by decide,?_⟩,by decide⟩
  intro q c d hc hd _
  by_cases q0 : q = 0
  · subst q
    change some (newHeader 4096 1) = some c at hc
    change some (Block.mk 32 (List.range 4)) = some d at hd
    cases hc; cases hd
    exact Or.inr (by decide)
  · simp [arm,s4,s3,s2,s1,back,smallAfter,published,seed,allocEffect,emptyHeap,
      Heap.alloc,Heap.setHeader,Heap.setPayload,Heap.header,findHeader,q0] at hc

theorem moveRun :
    boundNativePush baseline text referenceHost referenceNative s4.heap s4.desc s4.counter .move 8192 =
      some (.pushed fullAfter.heap fullAfter.desc) := by decide

theorem moveEdge : Edge baseline text referenceHost referenceNative pushPC (arm s4) successPC fullAfter :=
  .push _ _ _ .move 8192 (fun _ => movePlace) moveRun

theorem move_path : Path baseline successPC fullAfter := .step visit4 moveEdge
theorem visit5 : Path baseline pushPC (arm s5) :=
  .step (.step move_path (.again _)) (.guard _ (by decide))

-- Instantiate the universal bound at both the growing and the post-move visit.
def growthHypotheses := exact_point referenceLaws referenceNativeLaws visit4
def afterBackedgeHypotheses := exact_point referenceLaws referenceNativeLaws visit5

theorem growth_retires : retired (arm s4) fullAfter :=
  (success_retires decoded recognized referenceLaws referenceNativeLaws visit4 moveEdge (by decide)).1

theorem oldFact_refused : ¬ Current (observation s1) fullAfter :=
  retired_no_fact growth_retires (observation s1) (by decide)

theorem backedgeFact_refused : ¬ Current (observation s1) (arm s5) := by
  exact oldFact_refused

theorem stale_capture_valid : Current (observation s1) s1 := by
  constructor <;> rfl

-- The stale loop's extra scalar length observation and reads do not write
-- the vector. This is the projection of its decoded pc 32 (after pc 29)
-- and next pc 29: the retained index remains zero, but its old proof does not.
theorem captured_index : IndexCurrent (observation s1) 0 s1 :=
  ⟨stale_capture_valid,by decide⟩
theorem stale_index_refused : ¬ IndexCurrent (observation s1) 0 fullAfter :=
  fun h => oldFact_refused h.1
theorem backedge_index_refused : ¬ IndexCurrent (observation s1) 0 (arm s5) :=
  fun h => backedgeFact_refused h.1
theorem fresh_index_after_move : IndexCurrent (observation fullAfter) 0 fullAfter :=
  ⟨⟨rfl,rfl⟩,by decide⟩

theorem stale_read_refused_at_own_site :
    classify StaleIR.rows staleSite = some (.retainedIndex 8 10 32) ∧
    IndexCurrent (observation s1) 0 s1 ∧
    Path baseline successPC fullAfter ∧ ¬ IndexCurrent (observation s1) 0 fullAfter ∧
    Path baseline pushPC (arm s5) ∧ ¬ IndexCurrent (observation s1) 0 (arm s5) :=
  ⟨stale_shape,captured_index,move_path,stale_index_refused,visit5,backedge_index_refused⟩

-- Semantic P7 failure, not merely a changed-source or syntax rejection.
-- The malformed allocation path is reached after the same admitted prefix.
theorem p7_at_growth :
    Path p7Source pushPC (arm s4) ∧
    boundNativePush p7Source text referenceHost referenceNative s4.heap s4.desc s4.counter .move 8192 = none :=
  ⟨p7_visit4,p7_refuses
    (at_push decoded recognized referenceLaws referenceNativeLaws visit4).1
    (by decide) decodedP7 recognized referenceNativeLaws .move 8192⟩

def held : Loan := ⟨0,0,0⟩
def liveLoan : Frame := {arm s4 with sharedLoan := some held}
theorem loan_at_site :
    classify LoanIR.rows loanSite = some (.sharedLoan 22 31 25) ∧
    ¬ Exclusive (ghost liveLoan) liveLoan.desc.pointer.epoch :=
  ⟨loan_shape,loan_blocks held rfl⟩

theorem refusePlace : PlacementAt (arm s4) .refuse 0 := by
  intro a b _ _ k _ _ impossible
  exact False.elim (impossible rfl)

theorem failRun :
    boundNativePush baseline text referenceHost referenceNative s4.heap s4.desc s4.counter .refuse 0 =
      some (.trapped s4.heap s4.desc) := by decide
theorem failEdge : Edge baseline text referenceHost referenceNative pushPC (arm s4) failurePC (arm s4) :=
  .fail _ _ _ .refuse 0 (fun _ => refusePlace) failRun
theorem fail_path : Path baseline failurePC (arm s4) := .step visit4 failEdge

/-- Both actual modeled outcomes are reachable from the same full visit.
    A proof using the trap as success is false even with the exact image
    and exact push metadata, not just a different certificate. -/
theorem failure_refused_at_own_site :
    Path baseline failurePC (arm s4) ∧ ¬ Live (arm s4) ((arm s4).counter+1) ∧
    ¬ ∃ t, Edge baseline text referenceHost referenceNative failurePC (arm s4) successPC t :=
  ⟨fail_path,(failure_not_success decoded recognized referenceLaws referenceNativeLaws fail_path).2,
    fun ⟨_,e⟩ => failure_no_edge e⟩

def boundMove := bound_full clean BaseIR.rows baseSite baseline text verified
  referenceLaws referenceNativeLaws visit4 (by decide) .move 8192 movePlace
def boundRefusal := bound_full clean BaseIR.rows baseSite baseline text verified
  referenceLaws referenceNativeLaws visit4 (by decide) .refuse 0 refusePlace
def movedOwnership := success_ownership decoded recognized referenceLaws referenceNativeLaws visit4 moveEdge

#print axioms verified
#print axioms exact_point
#print axioms own_stale_refused
#print axioms own_loan_refused
#print axioms own_p7_refused
#print axioms visit4
#print axioms p7_visit4
#print axioms visit5
#print axioms growthHypotheses
#print axioms afterBackedgeHypotheses
#print axioms growth_retires
#print axioms stale_read_refused_at_own_site
#print axioms p7_at_growth
#print axioms loan_at_site
#print axioms failure_refused_at_own_site
#print axioms boundMove
#print axioms boundRefusal
#print axioms movedOwnership
#print axioms fresh_index_after_move

end Lkj.VectorBinding.Controls
