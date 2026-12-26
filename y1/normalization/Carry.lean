import Division

/-! # Paths and lower seams inside the split interval -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

theorem Touch.raise {p : Peak F x K r y} (v : Touch p.down i x) : Touch F i x := by
  obtain ⟨k,q,b⟩ := v
  rcases Nat.lt_or_ge i y with t|t
  · exact (touch ((p.left_iff t).mp b)).trans (touch p.bit)
  exact touch ((p.right_iff t).mp b).1

theorem Slice.move_path {p : Peak F x K r y} (h : Slice p T D Y a 1)
    (b : Peak T (x+1) k q j) (z : Joint A T D b a K r y)
    (l : a < i) (v : Touch F i x) : Touch T (i+1) (x+1) := by
  by_cases e : i = y
  · subst y
    rcases h.hit (fun z' => by omega) with m|⟨_,_,m⟩
    · rw [push_right _ (Nat.le_of_lt l)] at m
      exact touch m
    rw [push_right _ (Nat.le_of_lt l)] at m
    exact touch m
  have t := (p.survives v e).map (h.lower_move b z).inc
  change Touch _ (push a 1 i) (push a 1 x) at t
  rw [push_right _ (Nat.le_of_lt l),push_right _ (Nat.le_of_lt h.cut)] at t
  exact t.raise

namespace Division

theorem carry (d : Division A B a H g x) (l : a < i) (u : j ≤ x)
    (v : Touch A i j) : Touch B (i+1) (j+1) := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · subst j
    obtain ⟨Y,T,D,_,_,_,_,_,_,p,b,f,_,h,z⟩ := d.data
    have t := h.move_path b z l (v.change (take_same _ _) (Nat.lt_succ_self _))
    subst T
    exact t.change (take_same _ _).symm (Nat.lt_succ_self _)
  obtain ⟨k,q,b⟩ := v
  have z := (shift_image d.slide e).mpr b
  rw [push_right _ (Nat.le_of_lt l),push_right _ (by have := lt b;omega : a ≤ j)] at z
  exact touch z

theorem carry_down (d : Division A B a H g x) (l : a < j) (u : j ≤ x)
    (p : Peak (A.take (j+1)) j K r y) :
    ∃ k q i, ∃ b : Peak (B.take (j+1+1)) (j+1) k q i, ShiftCover p.down b.down a 1 := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · subst j;exact d.lower p
  let f := Stretch.shift a 1
  have m : Slide (A.take (j+1)) (B.take (j+1+1)) a 1 (j+1) := by
    apply ((d.slide.restrict e).congr (take_same _ _).symm).same (take_same _ _).symm
    intro i z
    change push _ _ _ < _
    unfold push;split <;> omega
  have h := m.peak (Stretch.shift_thin l 1) p
  have eq : f j = j+1 := push_right _ (Nat.le_of_lt l)
  rw [show (Stretch.shift a 1).up j = j+1 from eq] at h
  have t := d.move (Nat.le_of_lt l) e
  refine ⟨_,_,_,h,?_,t.inc.both_down p h eq⟩
  apply (t.first.congr (p.down_same.symm.restrict l)).same h.down_same.symm
  intro i w
  change push _ _ _ < _
  unfold push;split <;> omega

end Division

end OneY.Normalization.Table
