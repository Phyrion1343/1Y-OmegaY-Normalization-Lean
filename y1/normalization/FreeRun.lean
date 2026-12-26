import Runs

/-! # A minimum return leaves a removable independent interval -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F G X Y Z D : Table} {K r m a x n k q i j f y d : Nat}

theorem Slide.reflect (h : Slide X Z a d (x+1)) (g : Slide S A a d (x+1))
    (l : a < x) (u : Same Z A (x+d)) (v : Short Z (x+d) A (x+d) (x+d)) :
    Same S X x ∧ Short X x S x x := by
  have pre : Same S X x := by
    intro k q i j w
    have z := push_strict a d w
    rw [push_right _ (Nat.le_of_lt l)] at z
    have t := Nat.lt_succ_of_lt w
    exact (shift_image g t).symm.trans ((u.symm z).trans (shift_image h t))
  refine ⟨pre,?_⟩
  rcases compare_cols X x S x x with e|e|e
  · have same : Same S X (x+1) := by
      intro k q i j w
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with rfl|w'
      · exact e.all.symm
      exact pre w'
    have z := slide_same h (g.congr same) l (u.restrict (by omega))
    obtain ⟨_,_,_,_,b,c,_⟩ := v
    exact False.elim (c ((z (Nat.lt_succ_self _)).mpr b))
  · exact e
  have eq : (Stretch.shift a d).up x = x+d := push_right _ (Nat.le_of_lt l)
  have t := e.map g h (by rw [eq];exact u.symm) (Stretch.shift_thin l d)
  rw [eq] at t
  exact False.elim (v.asymm u t)

namespace Mismatch
variable {p : Peak G m K r a}
local notation "L" => ((n+1)*(m-a))

theorem free (h : Mismatch p X Z x n) (z : ¬ Touch p.down a m)
    (o : Ordered A) (s : Same A X (x+L+1)) (l : j ≤ n+1) :
    Free A a (j*(m-a)) := by
  intro k q i t e b w g
  cases j with
  | zero => simp at b;omega
  | succ j =>
    have eq := border_succ p.left j
    have e' := h.border_eq
    have prior : Same Z A (x+L) := h.prior.trans (s.symm.restrict (Nat.le_succ _))
    have bv : a+(j+1)*(m-a) < x+L := by
      have := border_mono m a (by omega : j ≤ n)
      have := h.first
      omega
    obtain ⟨_,_,u⟩ := (o.interval (touch g) b w).change prior bv
    have v := h.tiles.filled (by omega : j ≤ n+1) eq.symm e u
    rw [← eq] at v
    exact z (touch ((h.tiles.seam p (by omega) (Nat.le_refl _)).mp v))

theorem remove (h : Mismatch p X Z x n) (w : x+L < A.n)
    (s : Same A X (x+L+1)) (t : Ins S A a L) :
    Same S A x ∧ Short A x S x x := by
  have ax := h.first
  have ss := s.restrict (Nat.le_succ _)
  have r : x+1 ≤ S.n := by rw [t.width] at w;omega
  obtain ⟨v,e⟩ := Slide.reflect h.repeated (t.slide.restrict r) ax
    (h.prior.trans ss.symm) (by
      obtain ⟨i,k,q,l,b,c,z⟩ := h.lost
      exact ⟨_,_,_,l,(s (Nat.lt_succ_self _)).mpr b,c,
        fun ⦃_ _ _⦄ u g => (z u g).trans (s (Nat.lt_succ_self _)).symm⟩)
  exact ⟨v.trans (s.symm.restrict (by omega)),(s.symm.restrict (by omega : x+1 ≤ x+L+1)).short e⟩

end Mismatch

end OneY.Normalization.Table
