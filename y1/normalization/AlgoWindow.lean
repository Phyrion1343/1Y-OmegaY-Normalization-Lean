import AlgoSamples
import AlgoDegree
import AlgoCache

/-! # Exact profile queries from finitely many samples -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

/-- A finite window of layers, with the contribution of a full
window and of every partial window. Queries use absolute layer numbers. -/
structure Window where
  total : Nat
  ask : Nat → Nat → Nat

def Covers (M : Mat) (P : Totals) (i a b : Nat) (W : Window) : Prop :=
  layers M P i a + W.total = layers M P i b ∧
    ∀ k, a ≤ k → k < b → ∀ q,
      layers M P i a + W.ask k q = mass M P i (key k q)

def fitRow (M : Mat) (P : Totals) (i a d q : Nat) : List Int :=
  interpolate (fun t => (part M P i (a+t) (q+1) : Int)) d i

theorem layers_chunk (M : Mat) (P : Totals) (i a t : Nat) :
    layers M P i (a+t) = layers M P i a + ∑ j ∈ range t, part M P i (a+j) (i+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,layers_next,ih,sum_range_succ,Nat.add_assoc]

theorem fit_total (w : Weights M P i) (v : Clear (cuts M (i+1)) a (a+d)) (e : t ≤ d) :
    layers M P i a + (evaluate (fitRow M P i a d i) t 1).toNat = layers M P i (a+t) := by
  rw [layers_chunk M P i a t,fitRow,integral_exact (smooth_part w v (i+1)) e]
  simp only [← Nat.cast_sum,Int.toNat_natCast]

theorem fit_partial (w : Weights M P i) (v : Clear (cuts M (i+1)) a (a+d)) (e : t < d)
    (q : Nat) :
    (evaluate (fitRow M P i a d (min q i)) t 0).toNat = part M P i (a+t) (q+1) := by
  rw [fitRow,eval_exact (smooth_part w v _) e,Int.toNat_natCast]
  rcases Nat.le_total q i with z|z
  · rw [min_eq_left z]
  rw [min_eq_right z,part_past z]

@[noinline] def fitted (i a d : Nat) (C : Stored (Nat → List Int)) : Window :=
  let total := C.get i
  ⟨(evaluate total d 1).toNat,fun k q =>
    (evaluate total (k-a) 1).toNat + (evaluate (C.get (min q i)) (k-a) 0).toNat⟩

def window (M : Mat) (P : Totals) (i a b : Nat) : Window :=
  fitted i a (b-a) (memo (i+1) (fitRow M P i a (b-a)))

theorem covers_window (w : Weights M P i) (s : a ≤ b) (v : Clear (cuts M (i+1)) a b) :
    Covers M P i a b (window M P i a b) := by
  have z : Clear (cuts M (i+1)) a (a + (b-a)) := by rwa [Nat.add_sub_of_le s]
  simp only [Covers,window,fitted,memo_eq]
  constructor
  · rw [fit_total w z le_rfl,Nat.add_sub_of_le s]
  intro k l h q
  have e : k-a < b-a := by omega
  rw [← Nat.add_assoc,fit_total w z e.le,fit_partial w z e,
    Nat.add_sub_of_le l,mass,if_neg key_bot,tier_key,root_key]

#print axioms covers_window

end OneY.Normalization.Machine
