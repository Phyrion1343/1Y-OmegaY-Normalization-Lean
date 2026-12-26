import AlgoChange
import AlgoAccept
import FiniteRun

/-! # The single-step executable core is a refinement of CoreStep -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}
variable {R U : Sheet} {protect : Bool}

/-- Select a shortest controller for the earliest excess and use the
guarded update. The scan is restarted on every new sheet. -/
def coreAt (R : Sheet) (m t : Nat) : Sheet :=
  changeAt R (site R.cols (shortest R.cols m t) t) true

def core (R : Sheet) : Option Sheet :=
  (locate R.cols R.n).map fun z => coreAt R z.1 z.2

theorem coreAt_ok (u : Records A R) (o : Ordered A)
    (h : locate R.cols R.n = some (m,t)) :
    ∃ B, CoreStep A B ∧ Records B (coreAt R m t) := by
  rw [u.len] at h
  have g := shortest_ok u.shows o h
  obtain ⟨w,b,c,d⟩ := g.gate o
  obtain ⟨B,z⟩ := Rewrite.exists_for w true
  refine ⟨B,⟨w,by rw [b,c,d];exact g,z⟩,?_⟩
  unfold coreAt
  have q := site_eq u.shows w
  rw [c,d] at q
  rw [q]
  exact change_ok u z

theorem stop_iff (u : Records A R) (o : Ordered A) :
    locate R.cols R.n = none ↔ Regular A := by
  rw [u.len]
  exact locate_none u.shows o

theorem core_ok (u : Records A R) (o : Ordered A) :
    match core R with
    | none => Regular A
    | some S => ∃ B, CoreStep A B ∧ Records B S := by
  unfold core
  rcases h : locate R.cols R.n with _|⟨m,t⟩
  · exact (stop_iff u o).mp h
  exact coreAt_ok u o h

#print axioms core_ok

end OneY.Normalization.Machine
