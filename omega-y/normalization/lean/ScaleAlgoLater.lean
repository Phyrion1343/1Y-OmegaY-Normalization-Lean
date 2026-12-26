import ScaleAlgoLocal

/-!
Sound right-to-left selection of a later local failure. This shortcut consumes one step of the optional prefix budget.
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
variable {U' R' R₀ R₁ : Sheet}
def diffAt (M : Mat) (m i : ℕ) :=
  m < i ∧ ¬agree (predicted M (anchor M m) (period M m) i) (M i) i

instance (M : Mat) (m i : ℕ) : Decidable (diffAt M m i) := by unfold diffAt;infer_instance

def breaksAt (M : Mat) (n m t : ℕ) :=
  0 < m ∧ t < n ∧ ¬dom (M t) (predicted M (anchor M m) (period M m) t) t ∧
    relative M m (t-offset (anchor M m) m t) = true

instance (M : Mat) (n m t : ℕ) : Decidable (breaksAt M n m t) := by
  unfold breaksAt;infer_instance

def tryLater (M : Mat) (n m : Nat) : Option Nat :=
  let t := first n (diffAt M m)
  if breaksAt M n m t then some t else none

def later (M : Mat) (n m t : Nat) : Nat → Nat × Nat
  | 0 => (m,t)
  | j+1 => if j+1 ≤ m then (m,t) else
    match tryLater M n (j+1) with
    | some x => (j+1,x)
    | none => later M n m t j

theorem tryLater_ok (u : Shows A M A.n) (o : Ordered A)
    (h : tryLater M A.n m = some t) : Admissible A (m,t) := by
  let x := first A.n (diffAt M m)
  change (if breaksAt M A.n m x then some x else none) = some t at h
  split at h
  case isFalse => contradiction
  rename_i c
  obtain rfl := Option.some.inj h
  obtain ⟨b,l,e,g⟩ := c
  have y : diffAt M m x := first_ok l
  have f : accepts M m x := by
    refine ⟨b,y.1,?_,e⟩
    intro j z w
    have r : anchor M m < m := by
      obtain ⟨G,K,a,p⟩ := o.rise b (y.1.trans l)
      rw [anchor,rise_index p (u.restrict (y.1.trans l).le) (u (y.1.trans l))]
      exact p.peak.left
    rw [period,Nat.add_sub_of_le r.le] at w
    by_contra p
    exact Nat.not_le_of_lt z (first_le (P:=diffAt M m) (Nat.lt_trans z l) ⟨w,p⟩)
  obtain ⟨G,K,a,p⟩ := o.rise b (y.1.trans l)
  have k : anchor M m = a := rise_index p (u.restrict (y.1.trans l).le) (u (y.1.trans l))
  apply local_gate ⟨(accepts_iff u l y.1 p).mp f,_,_,p⟩ o
  intro H W J I b' i s _ z q w
  rw [k,q] at g
  exact relative_ok u s z w g

theorem later_ok (u : Shows A M A.n) (o : Ordered A)
    (h : Admissible A (m,t)) (b : Nat) : Admissible A (later M A.n m t b) := by
  induction b with
  | zero => exact h
  | succ j ih =>
    rw [later]
    split
    · exact h
    cases f : tryLater M A.n (j+1) with
    | some x => exact tryLater_ok u o f
    | none => exact ih

def fastChange (R : Sheet) (m t : Nat) : Sheet :=
  let z := later R.cols R.n m t (R.n-2)
  changeAt R (site R.cols z.1 z.2) false

theorem fastChange_ok (u : Records A R') (o : Ordered A) (h : Admissible A (m,t)) :
    ∃ B, Edit A B ∧ Records B (fastChange R' m t) := by
  obtain ⟨w,y,z⟩ := later_ok u.shows o h (A.n-2)
  obtain ⟨B,v⟩ := Rewrite.exists_for w false
  refine ⟨B,.inl ⟨w,false,v⟩,?_⟩
  simp only [fastChange,u.len,←y,←z,site_eq u.shows w]
  exact change_ok u v

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.fastChange_ok
