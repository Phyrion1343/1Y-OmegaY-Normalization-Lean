import AlgoCore
import Accelerate

/-! # An executable loop justified by the termination theorem -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}
variable {R U : Sheet} {protect : Bool}

/-- An optional fast pass must either recognize a regular input or
return a certified edit. After the finite budget, we use core. -/
structure Driver where
  fast : Sheet → Option Sheet
  correct : ∀ {A : Table} {R : Sheet}, Records A R → Ordered A →
    match fast R with
    | none => Regular A
    | some T => ∃ B, Edit A B ∧ Records B T

def basic : Driver where
  fast := core
  correct := by
    intro A R u o
    have z := core_ok u o
    cases h : core R with
    | none => rw [h] at z;exact z
    | some T =>
      rw [h] at z
      obtain ⟨B,e,v⟩ := z
      exact ⟨_,e.edit,v⟩

structure State where
  budget : Nat
  raw : Sheet
  valid : ∃ A, Records A raw ∧ Ordered A

def Smaller (s t : State) :=
  ∃ A B, Records A t.raw ∧ Records B s.raw ∧ Phase (t.budget,A) (s.budget,B)

theorem states_wf : WellFounded Smaller := by
  have z : ∀ p : Nat × Table, ∀ s : State, s.budget = p.1 →
      Records p.2 s.raw → Acc Smaller s := by
    intro p
    induction p using Phase.terminates.induction with
    | h p ih =>
      intro s g q
      apply Acc.intro
      rintro t ⟨A,B,v,w,b⟩
      have f : A = p.2 := v.unique q
      rw [g,f] at b
      exact ih (t.budget,B) b t rfl w
  constructor
  intro t
  obtain ⟨A,u,_⟩ := t.valid
  exact z (t.budget,A) t rfl u

instance : WellFoundedRelation State := ⟨Smaller,states_wf⟩

namespace Driver
variable (d' : Driver) (s' : State)

def tick : Option Sheet := if s'.budget = 0 then core s'.raw else d'.fast s'.raw

theorem finished (u : Records A s'.raw) (o : Ordered A) (h : d'.tick s' = none) :
    Regular A := by
  unfold tick at h
  split at h
  · have w := core_ok u o
    rw [h] at w
    exact w
  have w := d'.correct u o
  rw [h] at w
  exact w

theorem progress (u : Records A s'.raw) (o : Ordered A) (h : d'.tick s' = some R) :
    ∃ B, Records B R ∧ Phase (s'.budget,A) (s'.budget-1,B) ∧ Edit A B := by
  unfold tick at h
  split at h
  · rename_i e
    have w := core_ok u o
    rw [h] at w
    obtain ⟨B,v,y⟩ := w
    rw [e]
    exact ⟨B,y,.core v,v.edit⟩
  rename_i e
  have w := d'.correct u o
  rw [h] at w
  obtain ⟨B,v,y⟩ := w
  refine ⟨B,y,?_,v⟩
  have z : s'.budget-1+1 = s'.budget := by omega
  have t : Phase (s'.budget-1+1,A) (s'.budget-1,B) := .fast v
  rwa [z] at t

def advance (h : d'.tick s' = some R) : State where
  budget := s'.budget-1
  raw := R.cache
  valid := by
    obtain ⟨A,u,o⟩ := s'.valid
    obtain ⟨B,b,_,e⟩ := d'.progress s' u o h
    obtain ⟨_,w⟩ := e.change
    rw [Sheet.cache_eq]
    exact ⟨B,b,w.valid⟩

theorem decreases (h : d'.tick s' = some R) : Smaller (d'.advance s' h) s' := by
  obtain ⟨A,u,o⟩ := s'.valid
  obtain ⟨B,b,y,_⟩ := d'.progress s' u o h
  exact ⟨A,B,u,by change Records B R.cache;rwa [Sheet.cache_eq],y⟩

/-- Actual recursion. There is no step bound or width bound in the
function. The budget affects only the choice of rule. -/
def run (d : Driver) (s : State) : Sheet :=
  match h : d.tick s with
  | none => s.raw
  | some _ => run d (d.advance s h)
termination_by s
decreasing_by exact d.decreases s h

end Driver

#print axioms states_wf

end OneY.Normalization.Machine
