import ScalePeriod

/-!
The inequalities for return pairs survive a whole copy step.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
theorem Same.short (s : Same A B (m+1)) (l : Short A m C m m) : Short B m C m m :=
  (s.symm.match_col (Nat.lt_succ_self _) _).dom.trans_earlier l

theorem Short.change_right (v : Short A j B j j) (s : Same X B (j+1)) :
    Short A j X j j := v.trans_dom (s.symm.match_col (Nat.lt_succ_self _) _).dom

/-- Every matching return remains an upper bound until the first
difference. No assumption about a seed or a path is part of this test. -/
def Regular (A : Table) := ∀ ⦃r d j⦄, ¬ Over A r d j

theorem Regular.trim (h : Regular A) (n : Nat) : Regular (A.take n) := by
  intro r d j z
  have w := z.bound_end
  rw [take_n] at w
  exact h (z.change ((take_same _ _).symm.restrict (by omega)))

theorem Regular.small (w : A.n ≤ 2) : Regular A := by
  intro r d j z
  have := z.width
  have := z.start
  have := z.bound_end
  omega

theorem Over.before (h : Over A r d j) (p : Peak F m P a) (s : Same A p.down (m+1)) (o : Regular F)
    (l : r+d < m) : False := by
  have z := (s.restrict (Nat.le_succ _)).trans p.down_same
  have dp := h.width
  rcases Nat.lt_trichotomy (j+d) m with u|u|u
  · exact o (h.change (z.symm.restrict u))
  · subst m
    obtain ⟨B,t,v,e⟩ := h.failed
    have e' := e.trans (s.symm.short p.lt_down)
    exact o (show Over F r d j from
      ⟨dp,h.start,B,t.source (z.symm.restrict (by omega)),v.trans z,e'⟩)
  · have b := h.prior.restrict (show m-d+1 ≤ j by omega)
    have eq : m-d+d = m := by omega
    have q : Short A m F m m := s.symm.short p.lt_down
    exact o (show Over F r d (m-d) from
      ⟨dp,by omega,A,b.source (z.symm.restrict (by omega)),by rwa [eq],by rwa [eq]⟩)

theorem Regular.periodic (p : Peak F m P a) (eqm : a+L = m) (v : Regular F) (o : Ordered F)
    (s : Same A p.down (m+1)) (l : 0 < L)
    (t : Slide A A a L (n-L)) (w : A.n ≤ n) : Regular A := by
  subst m
  suffices ∀ i r d j, j+d = i → Over A r d j → False from
    fun ⦃r d j⦄ h => this _ r d j rfl h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro r d j eq h
    have start := h.start
    have last := h.bound_end
    rcases Nat.lt_or_ge (r+d) (a+L) with g|g
    · exact h.before p s v g
    have u := t.restrict (by omega : j+d-L+1 ≤ n-L)
    rcases Nat.lt_or_ge r (a+L) with b|b
    · rcases Nat.lt_or_ge a r with e|e
      · exact h.middle p o s e b g u
      rcases Nat.eq_or_lt_of_le (by omega : L ≤ d) with f|f
      · have er : r = a := by omega
        subst r;subst d
        exact h.impossible (by rw [Nat.add_sub_cancel] at u;exact u)
      have h' : Over A r (d-L+L) j := by rwa [Nat.sub_add_cancel (by omega : L ≤ d)]
      have z := h'.earlier e (by omega) (by omega) (by
        rw [show j+(d-L)+1 = j+d-L+1 by omega];exact u)
      exact ih _ (by omega : j+(d-L) < i) _ _ _ rfl z
    have h' : Over A (r-L+L) d (j-L+L) := by
      rwa [Nat.sub_add_cancel (by omega : L ≤ r),Nat.sub_add_cancel (by omega : L ≤ j)]
    have z := h'.later (by omega : a ≤ r-L) (by
      rw [show j-L+d+1 = j+d-L+1 by omega];exact u)
    exact ih _ (by omega : j-L+d < i) _ _ _ rfl z

theorem Regular.tile (p : Peak F m P a) (v : Regular F) (o : Ordered F)
    (t : Tiles p.down A a m n) (w : border m a n ≤ A.n) :
    Regular (A.take (border m a n)) := by
  cases n with
  | zero =>
    have l := Nat.le_of_lt (bound p.bit)
    simp only [border,Nat.zero_mul,Nat.add_zero] at w ⊢
    rw [((t.start.restrict (Nat.le_succ _)).trans p.down_same).cuts w (by omega)]
    exact v.trim _
  | succ n =>
    have l := p.left
    have d := t.period l (Nat.succ_pos 0) (Nat.le_refl (n+1))
    rw [Nat.one_mul] at d
    have e : border m a (n+1) = border m a n+(m-a) := by
      unfold border;rw [Nat.succ_mul];omega
    have s : Same (A.take (border m a (n+1))) A (border m a (n+1)) := take_same _ _
    have c : a+(m-a) = m := by omega
    apply periodic p c v o _ (Nat.sub_pos_of_lt l) (n:=border m a (n+1)) _ (Nat.min_le_left _ _)
    · exact (s.restrict (by have := border_ge m a n;omega)).trans t.start
    · rw [show border m a (n+1)-(m-a) = border m a n by omega]
      apply ((d.restrict (Nat.le_succ _)).source (s.restrict (by omega))).target s.symm
      intro i g
      unfold push;split <;> omega

theorem Regular.step (h : Regular A) (o : Ordered A) (v : Goes B A) : Regular B := by
  cases v with
  | pop => exact h.trim _
  | copy w p t l => exact Regular.tile p h o t l

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Regular.step
