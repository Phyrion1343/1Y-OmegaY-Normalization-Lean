import FreeRun

/-! # Pulling a first strict failure through a repeated block -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

theorem Packed.cancel_right (h : Packed B C g m) (s : Packed A C (g.comp f) n)
    (l : ∀ i, i < n → f i < m) : Packed A B f n := by
  intro k q i j v z
  have b := l j v
  rw [← h.image b]
  have y := s (k:=k) (q:=g q) (i:=g i) v (by change f.dn (g.dn (g i)) < j;simpa)
  change C k (g q) (g i) (g (f j)) ↔ Admit C _ _ _ _ ∧
    A k (f.dn (g.dn (g q))) (f.dn (g.dn (g i))) j at y
  rw [g.project,g.project] at y
  rw [y]
  refine and_congr_left fun u => ?_
  have w := h.admit_comp (f:=f) (k:=k) (q:=g q) (i:=g i)
    (by rw [g.project];exact Nat.lt_trans (f.strict z) b)
    (by rw [g.project,g.project];exact le u)
  rwa [g.project,g.project,and_iff_right (show Admit C g k (g q) (g i) from
    ⟨stop_right _ _ _ _ _,stop_right _ _ _ _ _⟩)] at w

/-- A return at r+d matches through j+d−1. Its first subsequent
difference at j+d is an overshoot. -/
structure Over (A : Table) (r d j : Nat) : Prop where
  width : 0 < d
  start : r < j
  failed : ∃ B, Slide A B r d (j+1) ∧ Same B A (j+d) ∧ Short B (j+d) A (j+d) (j+d)

namespace Over

theorem bound_end (h : Over A r d j) : j+d < A.n := by
  obtain ⟨_,_,_,_,_,_,_,b,_⟩ := h.failed
  exact bound b

theorem prior (h : Over A r d j) : Slide A A r d j := by
  obtain ⟨_,s,w,_⟩ := h.failed
  apply (s.restrict (Nat.le_succ _)).same w
  intro i l
  have z := push_strict r d l
  rwa [push_right _ (Nat.le_of_lt h.start)] at z

theorem change (h : Over A r d j) (s : Same X A (j+d+1)) : Over X r d j := by
  obtain ⟨B,t,u,i,k,q,l,b,c,e⟩ := h.failed
  exact ⟨h.width,h.start,B,t.congr (s.symm.restrict (by omega)),
    u.trans (s.symm.restrict (Nat.le_succ _)),i,k,q,l,(s (Nat.lt_succ_self _)).mpr b,c,
    fun ⦃_ _ _⦄ g' v' => (e g' v').trans (s (Nat.lt_succ_self _)).symm⟩

theorem pull (l : r < j) (v : 0 < d) (ax : a < j+d)
    (t : Slide A A a L (j+d+1))
    (z : Packed A B ((Stretch.shift a L).comp (Stretch.shift r d)) (j+1))
    (s : Same B A (j+d+L)) (q : Short B (j+d+L) A (j+d+L) (j+d+L)) :
    Over A r d j := by
  let f := Stretch.shift r d
  let g := Stretch.shift a L
  have e : f j = j+d := push_right _ (Nat.le_of_lt l)
  have w : g (f j) = j+d+L := by rw [e];exact push_right _ (Nat.le_of_lt ax)
  have m : Packed A A (g.comp f) j := by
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

end Over

end OneY.Normalization.Table
