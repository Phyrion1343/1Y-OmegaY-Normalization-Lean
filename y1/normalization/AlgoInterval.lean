import AlgoIncrement

/-! # The interval determining the rightmost entry -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

theorem transport_cap (u : Shows A M n) (l : i < n) (v : Column A x C)
    (e : i < x) (b : A K r i x) (j : Nat) (g : j < i) :
    min (M i j) (floor M j (key K r)) ≤ C j := by
  have t := Nat.lt_trans g l
  have a := (u l g).valid.min (u.floor_valid t (key K r))
  rcases label_cases (min (M i j) (floor M j (key K r))) with h|⟨k,q,h⟩
  · rw [h];exact bot_le
  have ⟨c,d⟩ := le_min_iff.mp (le_of_eq h.symm)
  have y := a h
  have f := (u l g).bit.mpr ⟨y,c⟩
  have z : RowAt A i k q := .inr (Table.root f)
  rw [h]
  exact (v (Nat.lt_trans g e)).high (Table.trans f
    (z.down b (key_le.mp ((u.floor_iff t y).mp d))))

theorem value_min (u : Shows A M n) (w : Weights M P n) (l : i < n)
    (v : Column A x C) (e : i < x) (b : A K r i x) :
    value P i (clip (M i) (key K r)) ≤ value P i C := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j t
  have z := mem_range.mp t
  have g := Nat.lt_trans z l
  change P j (min (M i j) _) ≤ _
  rw [←w.cap g]
  exact w.mono g (transport_cap u l v e b _ z)

theorem value_cross (u : Shows A M n) (w : Weights M P n) (l : i < n)
    (v : Column A x C) (e : i < x) (b : h < C i) :
    value P i (M i) + P i h < value P (i+1) C := by
  rcases label_cases (C i) with p|⟨K,r,p⟩
  · rw [p] at b
    exact False.elim (not_lt_of_ge bot_le b)
  rw [p] at b
  have z := (v e).get p
  have s := w.step l ((u.row l).mp (at_row z))
  have y := w.prev_le l u b
  have f := value_min u w l v e z
  rw [value_next,p]
  omega

theorem value_extend (l : i ≤ j) (e : value P i C < value P i D)
    (s : ∀ v, i ≤ v → v < j → C v = D v) : value P j C < value P j D := by
  induction l with
  | refl => exact e
  | @step t l ih =>
    rw [Nat.succ_eq_add_one,value_next,value_next,s t l (Nat.lt_succ_self _)]
    exact Nat.add_lt_add_right (ih fun v b f => s v b (Nat.lt_succ_of_lt f)) _

theorem value_prefix (u : Shows A M n) (w : Weights M P n) (o : Ordered A)
    (v : Column A x C) (e : i < x) (l : i < n) :
    value P i C ≤ value P i (M i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases compare_cols A x A i i with a|a|a
    · exact Nat.le_of_eq (value_col ((v.matches (u l) (Same.refl _ _) e.le le_rfl).mp a))
    case inr.inr => exact False.elim ((o e).blocks a)
    obtain ⟨j,k,q,g,b,z,c⟩ := a
    have t := Nat.lt_trans g l
    have y := Nat.lt_trans g e
    have d := (v y).less (u l g) (Same.refl A i) g b z
    have p := value_cross u w t (u l) g d
    have f := ih j g y t
    apply Nat.le_of_lt
    apply value_extend (Nat.succ_le_of_lt g)
    · rw [value_next];exact Nat.lt_of_le_of_lt (Nat.add_le_add_right f _) p
    intro r h r'
    exact ((v (Nat.lt_trans r' e)).shifted (c h r')).eq (u l r')

/-- Reading the suffix right to left, a nonzero entry belongs to this
exact interval. The upper bound also holds for an empty link. -/
theorem value_interval (u : Shows A M n) (w : Weights M P n) (o : Ordered A)
    (v : Column A x C) (e : i < x) (l : i < n) :
    value P (i+1) C ≤ value P i (M i) + P i (C i) ∧
    ∀ h < C i, value P i (M i) + P i h < value P (i+1) C :=
  ⟨by rw [value_next];exact Nat.add_le_add_right (value_prefix u w o v e l) _,
    fun _ f => value_cross u w l v e f⟩

end OneY.Normalization.Machine
