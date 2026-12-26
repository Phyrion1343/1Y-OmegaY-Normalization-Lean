import ScaleAlgoGreedy

/-!
Right-to-left reconstruction from a value. Exact on every ordered column, without increasing the numeral one unit at a time.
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
variable {P' V' : Weights}
open Finset
variable {L' J' G' : List Addr}
def byWeight (M : Mat) (P : Weights) : ℕ → ℕ → Col
  | 0,_ => []
  | i+1,d =>
    let L := pick P (M i) i d
    let a := (L.map (cost P i)).sum
    tag i L ++ byWeight M P i (d-a)

theorem byWeight_partial (u : Shows A M n) (v : Reads A x C) (w : satisfies M n P')
    (o : Ordered A) (b : j ≤ n) (e : j ≤ x) :
    (K,i) ∈ byWeight M P' j (partialValue P' C j) ↔ (K,i) ∈ C ∧ i < j := by
  induction j with
  | zero => simp [byWeight]
  | succ j ih =>
    have l : j < n := b
    have t : j < x := e
    obtain ⟨L,r,q,f⟩ := pick_eq u v w o l t
    have z : partialValue P' C (j+1) - (L.map (cost P' j)).sum = partialValue P' C j := by
      rw [partialValue_next,fiber_eq q,cost_eq _ _ r]
      exact Nat.add_sub_cancel _ _
    rw [byWeight]
    rw [f,z,List.mem_append,mem_tag,q,ih l.le t.le,Nat.lt_succ_iff,le_iff_eq_or_lt]
    by_cases h : i = j
    · subst i;tauto
    tauto

theorem byWeight_ok (u : Shows A M x) (v : Reads A x C)
    (w : satisfies M x P') (o : Ordered A) :
    Reads A x (byWeight M P' x (mass P' C)) := by
  rw [←partialValue_full v]
  intro k i
  rw [byWeight_partial u v w o le_rfl le_rfl,v.mem]
  exact and_iff_left_of_imp Table.lt

variable {e' : Expr}
theorem byWeight_snoc (r : 0 < len e') (u : Shows (code e') M (len e'))
    (w : satisfies M (len e') P') (m : ℕ) :
    Reads (code (snoc e' r m)) (len e') (byWeight M P' (len e') (m+1)) := by
  have c := digit_ok r u m
  have h := byWeight_ok (u.change (snoc_pre r m) le_rfl le_rfl) c w (code_order _)
  rwa [last_mass r u w m c] at h

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.byWeight_ok
#print axioms OmegaY.Normalization.Scale.Machine.byWeight_snoc
