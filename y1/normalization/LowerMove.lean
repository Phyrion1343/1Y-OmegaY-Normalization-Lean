import ApplyClone
import ShiftCover

/-! # The lower seam of a split covers the moved lower seam -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

theorem Slide.cover (s : Slide F T a 1 (x+1)) (l : a ≤ x)
    (w : F.n = x+1) (u : x+1 < T.n) : ShiftCover F T a 1 := by
  refine ⟨s.restrict (by omega),?_,fun l' _ => push_strict _ _ l',?_⟩
  · intro i h
    change push a 1 i < _
    unfold push;split <;> omega
  · intro k q i j v b
    exact (shift_image s (by omega : j < x+1)).mpr b

theorem Slice.lower_move {p : Peak F x K r y} (h : Slice p T D Y a 1)
    (b : Peak T (x+1) k q i) (j : Joint A T D b a K r y) :
    ShiftCover p.down b.down a 1 := by
  have l := h.cut
  rcases j with ⟨e,_⟩|⟨e,v,w,m,_⟩
  · exact Slide.cover (by rw [e];exact h.floor) (Nat.le_of_lt l) p.down_n (by rw [b.down_n];omega)
  subst y
  obtain ⟨rfl,rfl,rfl⟩ := Slice.lost b w m
  have s := (h.slide.congr p.down_same.symm).same b.down_same.symm (by
    intro j z
    change push _ _ _ < _
    unfold push;split <;> omega)
  refine ⟨s.restrict l,?_,fun v' _ => push_strict _ _ v',?_⟩
  · intro j z
    rw [p.down_n] at z
    change push a 1 j < _
    rw [b.down_n]
    unfold push;split <;> omega
  intro K' r' j t width y'
  rw [p.down_n] at width
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ width) with e|z'
  case inr => exact (shift_image s z').mpr y'
  subst t
  change b.down K' (push a 1 r') (push a 1 j) (push a 1 x)
  rw [push_right _ (Nat.le_of_lt l)]
  rcases Nat.lt_or_ge j a with z|z
  · have e := Nat.lt_of_le_of_lt (le y') z
    rw [push_left _ z,push_left _ e,b.left_iff (by omega),h.clone_earlier z]
    exact (h.pre (Nat.lt_succ_self _)).mpr ((p.left_iff z).mp y')
  have n := h.image z y'
  apply Classical.byContradiction
  intro missing
  obtain ⟨kl,ql,il⟩ := Slice.lost b n missing
  have neq := ((p.right_iff z).mp y').2
  change push a 1 r' = r at ql
  change push a 1 j = a+1 at il
  have := p.root_le
  unfold push at ql il
  apply neq
  repeat' split at *
  all_goals omega

end OneY.Normalization.Table
