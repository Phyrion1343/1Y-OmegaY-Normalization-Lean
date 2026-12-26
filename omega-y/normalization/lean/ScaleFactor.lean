import ScaleStream

/-!
Factorization of a shortest failing period through an intermediate return.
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
abbrev AtMost (A B : Table) (x : ℕ) := Dom (col A x) (col B x) x

theorem factor_one (l : a < i) (p : a ≤ r) (w : r ≤ a+e)
    (d : 0 < e) (v : 0 < L) (s : Slide A A a e i) (t : Slide A A r L (i+e))
    (f' : ¬ Over A a e i) (g' : ¬ Over A r L (i+e))
    (m' : Slide A B a (e+L) (i+1)) (pre : Same B A (i+e+L)) (cmp : AtMost B A (i+e+L)) :
    Slide A A a e (i+1) ∧ Slide A B r L (i+e+1) := by
  have m : Span A B (push r L ∘ push a e) (i+1) := by
    rw [shift_pair p w L];exact m'
  have b : r < i+e := by omega
  have ie := push_right (d:=e) l.le
  have ge := push_right (d:=L) b.le
  obtain ⟨X,u⟩ := move_last s l
  have g₀ : Span X B (push r L) (push a e i) := by
    rw [ie]
    apply (t.source u.pre).target pre.symm
    intro j hj
    exact (t.strict hj).trans_eq ge
  have g₁ := u.slide.cancel_point m g₀ (Single.push l e) (by rw [ie];exact Single.push b L)
  rw [ie] at g₁
  have c : Match A (i+e) X (i+e) (i+e) := by
    rcases u.pre.symm.tri with q|q|q
    · obtain ⟨Y,y⟩ := move_last t b
      have v' := Slide.strict_lt y.slide g₁ b (y.pre.trans pre.symm) q
      exact (g' ⟨v,b,Y,y.slide,y.pre,v'.trans_dom cmp⟩).elim
    · exact q
    exact (f' ⟨d,l,X,u.slide,u.pre,q⟩).elim
  have e' := u.pre.column c.symm
  refine ⟨u.slide.target e' ?_,g₁.source e'.symm⟩
  intro j w'
  rw [← ie]
  exact Nat.lt_succ_of_le (s.strict.monotone (Nat.le_of_lt_succ w'))

def Prior (A : Table) (t : Nat) := Regular (A.take t)

theorem Prior.block (h : Prior A t) (l : i+d < t) : ¬Over A r d i :=
  fun v => h (v.change ((take_same _ _).restrict l))

theorem Over.factor (h : Over A a (e+L) j) (w : Prior A (j+(e+L)))
    (p : a ≤ r) (b : r ≤ a+e) (d : 0 < e) (v : 0 < L)
    (s : Slide A A r L (a+e+1)) : Over A r L (j+e) := by
  have z := h.start
  have base : Slide A A a e (a+1) := by
    refine s.cancel_right (f:=push a e) ?_ ?_
    · rw [shift_pair p b];exact h.prior.restrict z
    · intro i hi;unfold push;split <;> omega
  have both : ∀ i, a < i → i ≤ j → Slide A A a e i ∧ Slide A A r L (i+e) := by
    intro i u
    induction u with
    | refl => exact fun _ => ⟨base,by rw [show a+1+e = a+e+1 by omega];exact s⟩
    | @step i l ih =>
      intro t
      obtain ⟨f,g⟩ := ih (by omega)
      rw [show i+1+e = i+e+1 by omega]
      exact factor_one l p b d v f g (w.block (by omega)) (w.block (by omega))
        (h.prior.restrict t) (Same.refl _ _) (Dom.refl _ _)
  obtain ⟨f,g⟩ := both j z (Nat.le_refl _)
  obtain ⟨B,u,y,q⟩ := h.failed
  rw [← Nat.add_assoc] at y q
  apply Classical.byContradiction
  intro bad
  exact bad ⟨v,by omega,B,(factor_one z p b d v f g (w.block (by omega)) bad u y
    q.1).2,y,q⟩

end Table

end OmegaY.Normalization.Scale
