import Strength

/-! # Transporting failed and successful returns across independent insertions -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

theorem Over.from_composite (l : r < j) (v : 0 < d) (ax : a < j+d)
    (t : Slide A X a L (j+d+1))
    (z : Packed A B ((Stretch.shift a L).comp (Stretch.shift r d)) (j+1))
    (s : Same B X (j+d+L)) (q : Short B (j+d+L) X (j+d+L) (j+d+L)) :
    Over A r d j := by
  let f := Stretch.shift r d
  let g := Stretch.shift a L
  have e : f j = j+d := push_right _ (Nat.le_of_lt l)
  have w : g (f j) = j+d+L := by rw [e];exact push_right _ (Nat.le_of_lt ax)
  have m : Packed A X (g.comp f) j := by
    apply (z.restrict (Nat.le_succ _)).same s
    intro i b
    rw [← w]
    exact (g.comp f).strict b
  have o := t.cancel_right m (by
    intro i u
    exact Nat.lt_succ_of_le (Nat.le_of_lt (by rw [← e];exact f.strict u)))
  obtain ⟨C,h⟩ := move_last o l
  have b : Packed C B g (f j) := by
    have u := t.restrict (show f j ≤ j+d+1 by omega)
    apply (u.congr (by rw [e];exact h.pre.symm)).same s.symm
    intro i hi
    rw [← w]
    exact g.strict hi
  have a' := h.slide.cancel_point z (Stretch.linear_shift r d) (Nat.le_of_lt l)
    (b.restrict (f.strict l))
  rw [e] at a'
  have q' := (Slide.reflect a' t ax s q).2
  exact ⟨v,l,C,h.slide,h.pre,q'⟩

theorem Slide.pull_over (s : Slide A X a L (j+d+1)) (l : a ≤ r)
    (h : Over X (r+L) d (j+L)) : Over A r d j := by
  obtain ⟨B,p,m,b⟩ := h.failed
  rw [show j+L+d = j+d+L by omega] at m b
  have rj : r < j := by have := h.start;omega
  refine Over.from_composite rj h.width (by omega) s ?_ m b
  have eq := commute ((Stretch.linear_shift a L).sub l) d
  rw [show (Stretch.shift a L).up r = r+L from push_right _ l] at eq
  rw [eq]
  apply Packed.comp (s.restrict (by omega : j+1 ≤ j+d+1)) p
  intro i t
  change push a L i < _
  unfold push;split <;> omega

theorem Slide.push_over (s : Slide F X a L (j+d+1)) (l : a ≤ r)
    (f : Filled X a L) (e : Enough X F a L r (r+d)) (h : Over F r d j) :
    Over X (r+L) d (j+L) := by
  have v := h.width
  have h' := h.start
  have z : a < j+d := by omega
  obtain ⟨B,t,w,c⟩ := h.failed
  have h0 : Slide F X a L (j+d) := s.restrict (Nat.le_succ (j+d))
  obtain ⟨C,m⟩ := move_last (h0.congr w.symm) z
  have lost : Short C (j+d+L) X (j+d+L) (j+d+L) := by
    have q' := c.map m.slide s
      (by rw [show (Stretch.shift a L).up (j+d) = j+d+L from push_right _ (Nat.le_of_lt z)]
          exact m.pre) (Stretch.shift_thin z L)
    rwa [show (Stretch.shift a L).up (j+d) = j+d+L from push_right _ (Nat.le_of_lt z)] at q'
  refine ⟨v,Nat.add_lt_add_right h' L,C,?_,?_,?_⟩
  · let g := Stretch.shift a L
    have a' : Match F r F (r+d) r := by
      intro k q i u
      exact (shift_anchor h.prior h' u).symm
    have match' := h0.pair l (show r < r+d by omega) (by omega) f e a'
    have first : Slide X C (r+L) d (r+L+1) := by
      apply initial_slide (m.pre.restrict (by omega))
      intro k q i u
      rw [show r+L+d = r+d+L by omega,m.pre (show r+d+L < j+d+L by omega)]
      exact (match' u).symm
    have t' : Packed F C ((Stretch.shift (r+L) d).comp g) (j+1) := by
      rw [← show g r = r+L from push_right _ l,commute_at ((Stretch.linear_shift a L).sub l)]
      exact t.comp m.slide (by
        intro i u
        change push _ _ _ < _
        unfold push;split <;> omega)
    have z' := (h0.restrict (by omega : j+1 ≤ j+d)).cancel_point t'
      ((Stretch.linear_shift a L).sub l) (Nat.le_of_lt h')
      (by rw [show (Stretch.shift a L).up r = r+L from push_right _ l];exact first)
    rwa [show (Stretch.shift a L).up j = j+L from push_right _ (by omega : a ≤ j)] at z'
  · rw [show j+L+d = j+d+L by omega];exact m.pre
  rwa [show j+L+d = j+d+L by omega]


theorem Ins.over (h : Ins A B a L) (l : a ≤ r) :
    Over B (r+L) d (j+L) ↔ Over A r d j := by
  constructor
  · intro v
    have z := v.bound_end
    rw [h.width] at z
    exact Slide.pull_over (h.slide.restrict (by omega : j+d+1 ≤ A.n)) l v
  intro v
  apply Slide.push_over (h.slide.restrict v.bound_end) l _ _ v
  · intro k q i u b
    exact False.elim (h.free u (lt b) (Nat.le_refl _) b)
  intro _ k q b
  rcases Nat.eq_or_lt_of_le (Nat.zero_le L) with e|e
  · have := lt b;omega
  exact False.elim (h.free (Nat.le_refl _) (by omega) (Nat.le_refl _) b)

theorem Ins.passed (h : Ins A B a L) (l : a ≤ i) :
    Passed B (i+L) K (push a L q) (t+L) ↔ Passed A i K q t := by
  constructor
  · intro v r d j z w e o
    refine v (Nat.add_le_add_right z L) (by omega) ?_ ((h.over (Nat.le_trans l z)).mpr o)
    intro f
    have b := h.rel.mpr (e (by omega))
    rwa [push_right _ l,push_right _ (by omega : a ≤ r+d),
      show r+d+L = r+L+d by omega] at b
  intro v r d j z w e o
  have g := o.start
  have o' : Over A (r-L) d (j-L) := (h.over (by omega : a ≤ r-L)).mp
    (by rw [Nat.sub_add_cancel (by omega : L ≤ r),Nat.sub_add_cancel (by omega : L ≤ j)]
        exact o)
  refine v (by omega) (by omega) ?_ o'
  intro f
  apply h.rel.mp
  rw [push_right _ l,push_right _ (by omega : a ≤ r-L+d),show r-L+d+L = r+d by omega]
  exact e (by omega)

end OneY.Normalization.Table
