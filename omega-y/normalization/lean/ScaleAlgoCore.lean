import ScaleAlgoChange

/-!
Each successful call realizes a CoreStep. None characterizes regularity.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
variable {R : Sheet}
/-- Select a shortest controller for the earliest excess and use the
guarded update. The scan is restarted on every new sheet. -/
def coreAt (R : Sheet) (m t : Nat) : Sheet :=
  changeAt R (site R.cols m t) true

def core (R : Sheet) : Option Sheet :=
  (locate R.cols R.n).map fun z => coreAt R z.1 z.2

theorem coreAt_ok (u : Records A R) (o : Ordered A)
    (h : locate R.cols R.n = some (m,t)) :
    ∃ B, CoreStep A B ∧ Records B (coreAt R m t) := by
  rw [u.len] at h
  have g := locate_ok u.shows o h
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
  refine ⟨locate_none u.shows o,fun reg => ?_⟩
  rcases h : locate R.cols A.n with _|⟨m,t⟩
  · rfl
  have e := coreAt_ok (m:=m) (t:=t) u o (by rw [u.len]; exact h)
  exact ((CoreStep.exists_iff o).mp ⟨_,e.choose_spec.1⟩ reg).elim

theorem core_ok (u : Records A R) (o : Ordered A) :
    match core R with
    | none => Regular A
    | some S => ∃ B, CoreStep A B ∧ Records B S := by
  unfold core
  rcases h : locate R.cols R.n with _|⟨m,t⟩
  · exact (stop_iff u o).mp h
  exact coreAt_ok u o h



end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.stop_iff
#print axioms OmegaY.Normalization.Scale.Machine.core_ok
