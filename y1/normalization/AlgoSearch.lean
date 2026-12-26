import AlgoLabels

/-! # Finite first and last searches -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}

/-- First and last indices in a finite range. Both return n on failure. -/
def first (n : Nat) (P : Nat → Prop) [DecidablePred P] : Nat :=
  n - Nat.findGreatest (fun i => 0 < i ∧ P (n-i)) n

def last (n : Nat) (P : Nat → Prop) [DecidablePred P] : Nat :=
  let i := Nat.findGreatest P (n-1)
  if i < n ∧ P i then i else n

section
variable {P : Nat → Prop} [DecidablePred P]

theorem first_bound : first n P ≤ n := Nat.sub_le _ _

theorem first_le (l : i < n) (p : P i) : first n P ≤ i := by
  have e := Nat.le_findGreatest (P:=fun x => 0 < x ∧ P (n-x))
    (Nat.sub_le n i) ⟨by omega,by rwa [show n-(n-i) = i by omega]⟩
  unfold first
  omega

theorem first_ok (l : first n P < n) : P (first n P) := by
  unfold first at *
  let Q := fun x => 0 < x ∧ P (n-x)
  have h : Nat.findGreatest Q n ≠ 0 := by
    intro e
    change n - Nat.findGreatest Q n < n at l
    rw [e,Nat.sub_zero] at l
    exact Nat.lt_irrefl _ l
  exact ((Nat.findGreatest_eq_iff (P:=Q) (m:=Nat.findGreatest Q n) (k:=n)).mp rfl).2.1 h |>.2

theorem first_eq (l : i < n) (p : P i) (a : ∀ j < i, ¬P j) : first n P = i := by
  have u := first_le l p
  exact Nat.le_antisymm u (Nat.le_of_not_lt (fun h => a _ h (first_ok (Nat.lt_trans h l))))

theorem first_miss (z : ∀ i < n, ¬P i) : first n P = n :=
  Nat.le_antisymm first_bound (Nat.le_of_not_lt (fun h => z _ h (first_ok h)))

theorem last_bound : last n P ≤ n := by
  unfold last;dsimp only;split
  · rename_i h;exact Nat.le_of_lt h.1
  exact Nat.le_refl _

theorem last_ok (l : last n P < n) : P (last n P) := by
  unfold last at *
  dsimp only at *
  by_cases h : Nat.findGreatest P (n-1) < n ∧ P (Nat.findGreatest P (n-1))
  · rw [if_pos h];exact h.2
  rw [if_neg h] at l
  exact False.elim (Nat.lt_irrefl _ l)

theorem last_found (l : i < n) (p : P i) : last n P < n ∧ i ≤ last n P := by
  have u := Nat.findGreatest_spec (by omega : i ≤ n-1) p
  have y := Nat.findGreatest_le (P:=P) (n-1)
  have s : Nat.findGreatest P (n-1) < n := by omega
  simp only [last,if_pos (And.intro s u)]
  exact ⟨s,Nat.le_findGreatest (by omega) p⟩

theorem last_eq (l : i < n) (p : P i) (a : ∀ j, i < j → j < n → ¬P j) :
    last n P = i := by
  have u := last_found l p
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun h => a _ h u.1 (last_ok u.1))) u.2

theorem last_miss (z : ∀ i < n, ¬P i) : last n P = n :=
  Nat.le_antisymm last_bound (Nat.le_of_not_lt (fun h => z _ h (last_ok h)))

end

end OneY.Normalization.Machine
