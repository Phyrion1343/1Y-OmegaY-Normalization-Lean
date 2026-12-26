import Exact

/-! # A second anchor after each seam in the low return case -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C X : Table} {x y v K r L s k q i b m n d e : Nat} {f : Stretch}

theorem pull_after (l : y ≤ i) (d : Nat) : y ≤ pull y d i := by
  unfold pull; split <;> omega

/-- Each bit on or to the right of the original root at a lowered seam
can pass through the other anchor. -/
theorem Peak.join_anchor (u : Peak X v L s y)
    (link : u.down L s y (y+d)) (a : u.down k q i v) (b : y ≤ i) (hi : q ≤ y+e) :
    u.down k (pull y e q) y (y+d) := by
  rcases u.right_low b a with t|⟨r,g⟩
  · have z := layer link t
    rcases Nat.lt_or_ge q y with l|l
    · rw [pull_left _ (Nat.le_of_lt l)]
      have h := root a
      have p := (u.left_iff l).mp h
      exact refine z ((u.down_same u.left).mpr p)
    · rw [pull_gap l hi]; exact z
  · subst k
    have l := Nat.lt_of_lt_of_le g u.root_le
    rw [pull_left _ (Nat.le_of_lt l)]
    have z : X L q q y := (u.left_iff l).mp (root a)
    have sy : X L q q s := by
      rcases Nat.eq_or_lt_of_le u.root_le with eq|lt'
      · rw [eq]; exact z
      · exact prior z (source u.bit lt') g
    exact refine link ((u.down_same (Nat.lt_of_le_of_lt u.root_le u.left)).mpr sy)

theorem Tiles.bridge (u : Peak X v L s y) (t : Tiles u.down C y v n)
    (link : u.down L s y (y+d)) (l : b+1 ≤ n)
    (pre : ∀ {k q i}, i < y → (u.down k q i (y+d) ↔ u.down k q i y))
    (a : i < border v y b) :
    C k q i (border v y b+d) ↔ C k q i (border v y b) := by
  have dv := lt link
  have yd := bound link
  rw [u.down_n] at yd
  have yv := u.left
  let P := (b+1)*(v-y)
  let R := b*(v-y)
  have j : border v y b = y+P := border_succ yv b
  have z : border v y b+d = push y P (y+d) := by
    rw [j,push_right _ (by omega : y ≤ y+d)]; omega
  rcases Nat.lt_or_ge i y with lo|lo
  · by_cases qi : q ≤ i
    · rw [z,t.seam u (by omega : b ≤ n) (Nat.le_of_lt lo)]
      have p := shift_image (k:=k) (q:=q) (i:=i) (t.block (b+1) l) yd
      rw [push_left _ lo,push_left _ (by omega : q < y)] at p
      rw [p,pre lo,u.down_same yv,u.left_iff lo]
    · exact iff_of_false (fun g => qi (le g)) (fun g => qi (le g))
  · have mid := shift_middle (k:=k) (q:=q) (t.block (b+1) l) yd dv lo
      (by change i < y+P; omega)
    rw [z,j]
    refine mid.trans (and_iff_left_of_imp ?_)
    intro c
    rw [← j] at c
    have h : pull y R i < v := by
      change i < v+R at a
      unfold pull; split <;> omega
    have v' : C k q i (push y R v) := by rw [push_right _ (Nat.le_of_lt yv)]; exact c
    have e : u.down k (pull y R q) (pull y R i) v :=
      Packed.under (t.block b (by omega)) v' (Nat.lt_succ_self _) h
    have ql := le c
    have pq : pull y P q = pull y P (pull y R q) := by
      rcases (by omega : q ≤ y ∨ y < q) with g|g
      · rw [pull_left R g]
      · rw [pull_gap (Nat.le_of_lt g) (by omega),
          pull_gap (pull_after (Nat.le_of_lt g) R) (by unfold pull; split <;> omega)]
    change u.down k (pull y P q) y (y+d)
    rw [pq]
    exact u.join_anchor link e (pull_after lo R) (by unfold pull; split <;> omega)

theorem bridge_square (l : f.Linear (y+b)) (z : f (y+b) = y+m+d)
    (s : ∀ i, i < y → f i = i) :
    f.comp (Stretch.shift y b) = (Stretch.shift y m).comp (Stretch.shift y d) := by
  apply Stretch.ext_up
  intro i
  change f (push y b i) = push y m (push y d i)
  rcases Nat.lt_or_ge i y with a|a
  · rw [push_left _ a,push_left _ a,push_left _ a,s _ a]
  · rw [push_right _ a,push_right _ a,push_right _ (by omega : y ≤ i+d),
      l (by omega : y+b ≤ i+b),z]; omega

end OneY.Normalization.Table
