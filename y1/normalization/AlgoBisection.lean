import AlgoGreedy

/-! # Exact inversion by binary search in the layer number -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

/-- Search a half-open interval. On failure return the upper endpoint. -/
def bisect (F : Nat → Prop) [DecidablePred F] (a b : Nat) : Nat :=
  if a < b then
    let m := (a+b)/2
    if F m then bisect F a m else bisect F (m+1) b
  else b
termination_by b-a
decreasing_by all_goals omega

variable {F : Nat → Prop} [DecidablePred F]

theorem bisect_eq (h : ∀ j k, j ≤ k → F j → F k) (a b : Nat) (u : a ≤ first n F)
    (v : first n F ≤ b) (z : b ≤ n) : bisect F a b = first n F := by
  rw [bisect]
  split
  · rename_i l
    dsimp only
    split
    · rename_i y
      exact bisect_eq h a ((a+b)/2) u (first_le (by omega) y) (by omega)
    rename_i y
    have f : (a+b)/2 < first n F := by
      by_contra! t
      exact y (h _ _ t (first_ok (by omega)))
    exact bisect_eq h ((a+b)/2 + 1) b f v z
  omega
termination_by b-a
decreasing_by all_goals omega

def takeFast (P : Totals) (i a : Nat) : Label :=
  if a = 0 then ⊥ else
    let k := bisect (fun j => a ≤ P i (key j i)) 0 a
    let q := first (i+1) (fun t => a ≤ P i (key k t))
    key k q

theorem takeFast_eq (w : Weights M P n) (l : i < n) (a : Nat) :
    takeFast P i a = takeMass P i a := by
  have h : ∀ j k, j ≤ k → a ≤ P i (key j i) → a ≤ P i (key k i) := by
    intro j k e z
    exact z.trans (w.mono l (key_le.mpr (by omega)))
  simp only [takeFast,takeMass,bisect_eq (F:=fun j => a ≤ P i (key j i)) h 0 a
    (Nat.zero_le (first a _)) first_bound le_rfl]

def readFast (M : Mat) (P : Totals) : Nat → Nat → Col
  | 0, _ => fun _ => ⊥
  | i+1, d =>
    let h := takeFast P i (d - value P i (M i))
    let C := readFast M P i (d - P i h)
    fun j => if j = i then h else C j

theorem readFast_eq (w : Weights M P n) (d : Nat) :
    readFast M P n d = readColumn M P n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [readFast,readColumn,takeFast_eq w (Nat.lt_succ_self n),ih (w.trim (Nat.le_succ n))]

#print axioms readFast_eq

end OneY.Normalization.Machine
