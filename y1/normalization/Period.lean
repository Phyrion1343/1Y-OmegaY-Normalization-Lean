import Touch

/-! # Periods of the copy diagram and bottom paths through all seams -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C : Table} {x y K g k n m d e i j : Nat} {p : Peak A x K g y}

theorem slide_sum (s : Slide A B y d n) (t : Slide B C y e m)
    (l : ∀ j, j < n → push y d j < m) : Slide A C y (d+e) n := by
  have eq : (Stretch.shift y e).comp (Stretch.shift y d) = Stretch.shift y (d+e) := by
    apply Stretch.ext_up
    intro i
    change push y e (push y d i) = push y (d+e) i
    unfold push; repeat' split
    all_goals omega
  have h := Packed.comp s t l
  rw [eq] at h
  exact h

/-- A stretch by any positive whole number of blocks can be applied
to the entire initial segment, including its final lowered seam. -/
theorem Tiles.period (h : Tiles A B y x n) (yx : y < x) (a : 0 < k) (b : j+k ≤ n) :
    Slide B B y (k*(x-y)) (border x y j+1) := by
  let L := k*(x-y)
  have yx' : x ≤ y+L := by
    have u := Nat.mul_le_mul_right (x-y) a
    rw [Nat.one_mul] at u
    unfold L; omega
  have w := border_ge x y j
  obtain ⟨C,s,t,_⟩ := extend_slide (B:=B) (A:=B) (d:=L) (Same.refl _ _)
    (show y < border x y j by omega) (by
      intro r q i l
      exact (shift_anchor (h.block k (by omega)) (by omega) l).trans (h.start (Nat.lt_succ_of_lt yx) |>.symm))
  have r : Tiles A C y x (j+k) := by
    refine ⟨(s.restrict (by omega)).trans h.start,?_⟩
    intro u hu
    rcases Nat.lt_or_ge u k with l|l
    · apply Packed.same (h.block u (by omega)) s.symm
      intro i g
      have z := Nat.mul_le_mul_right (x-y) (show u+1 ≤ k by omega)
      rw [Nat.succ_mul] at z
      change push y (u*(x-y)) i < y+L+1
      unfold L push; split <;> omega
    · have z := Nat.mul_le_mul_right (x-y) (show u-k ≤ j by omega)
      have p := slide_sum (h.block (u-k) (by omega)) t (by
        intro i g; unfold push border; split <;> omega)
      rw [show (u-k)*(x-y)+L = u*(x-y) by
        unfold L; rw [← Nat.add_mul,Nat.sub_add_cancel l]] at p
      exact p
  apply Packed.same t (r.agree (h.restrict b) yx)
  intro i l
  change push y L i < border x y (j+k)+1
  unfold L push border at *
  rw [Nat.add_mul]; split <;> omega

theorem Tiles.joint (h : Tiles p.down B y x n) (l : j+1 ≤ n)
    (t : Touch p.down y x) : Touch B (border x y j) (border x y (j+1)) := by
  obtain ⟨k,q,u⟩ := t
  have z := (shift_image (h.block (j+1) l) (Nat.lt_succ_self _)).mpr u
  rw [push_base,push_right _ (Nat.le_of_lt p.left),← border_succ p.left] at z
  exact touch z

theorem Tiles.returns (h : Tiles p.down B y x n) (l : j ≤ n)
    (t : Touch p.down i x) : Touch B i (border x y j) := by
  rcases Nat.lt_or_ge i y with a|a
  · obtain ⟨k,q,u⟩ := t
    have z := (shift_image (h.block j l) (Nat.lt_succ_self _)).mpr u
    rw [push_left _ a,push_right _ (Nat.le_of_lt p.left)] at z
    exact touch z
  · have b := p.lower_touch a t
    induction j with
    | zero => simpa [border] using t.change h.start (Nat.lt_succ_self _)
    | succ j ih => exact (ih (by omega)).trans (h.joint l b)

theorem Tiles.returns_at (h : Tiles p.down B y x n) (a : 0 < j) (l : j ≤ n)
    (t : Touch p.down y x) : Touch B x (border x y j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with r|r
    · subst j; simpa [border] using h.joint l t
    · exact (ih r (by omega)).trans (h.joint l t)

end OneY.Normalization.Table
