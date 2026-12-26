import ScaleOver

/-!
Three cases for the first endpoint of a failing return in a tiled segment.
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
theorem shift_pair (lr : r ≤ a) (w : a ≤ r+e) (L : Nat) :
    push a L ∘ push r e = push r (e+L) := by
  funext i
  simp only [Function.comp_apply,push]
  split_ifs <;> omega

theorem commute (l : a ≤ r) (d L : ℕ) :
    push a L ∘ push r d = push (r+L) d ∘ push a L := by
  funext i
  simp only [Function.comp_apply,push]
  split_ifs <;> omega

namespace Over

theorem earlier (h : Over A r (e+L) j) (l : r ≤ a) (w : a ≤ r+e) (v : 0 < e)
    (s : Slide A A a L (j+e+1)) : Over A r e j := by
  obtain ⟨B,p,m,b⟩ := h.failed
  rw [← Nat.add_assoc] at m b
  exact pull h.start v (by have := h.start;omega) s
    (by rw [shift_pair l w];exact p) m b

theorem later (h : Over A (r+L) d (j+L)) (l : a ≤ r)
    (s : Slide A A a L (j+d+1)) : Over A r d j := by
  obtain ⟨B,p,m,b⟩ := h.failed
  rw [show j+L+d = j+d+L by omega] at m b
  have rj : r < j := by have := h.start;omega
  refine pull rj h.width (by omega) s ?_ m b
  rw [commute l]
  apply Span.join (s.restrict (by omega : j+1 ≤ j+d+1)) p
  intro i t
  unfold push;split <;> omega

theorem impossible (h : Over A a L j) (s : Slide A A a L (j+1)) : False := by
  obtain ⟨B,t,v,u⟩ := h.failed
  have r := slide_same t s h.start.le (v.restrict (by have := h.start;omega))
  exact u.2 (r.match_col (Nat.lt_succ_self _) _)

end Over

theorem Slide.across (s : Slide A A a L (b+1)) (u : a ≤ i) (v : i < a+L)
    (l : a ≤ r) (w : r ≤ b) (h : A g i (r+L)) : A g i (a+L) := by
  rcases l.eq_or_lt with e|e
  · rwa [e]
  have z : Group (push a L) a i := by
    have t := Group.pushPull a L i
    rwa [pull_gap u v.le] at t
  have y : A g i (push a L r) := by rw [push_right l];exact h
  have o := (s.back (Nat.lt_succ_of_le w) e z y).1
  rw [push_at] at o
  exact o.resolve_left (fun m => v.ne m.1)

theorem Peak.no_cross (p : Peak F (a+L) P a) (o : Ordered F)
    (w : Same A p.down (a+L+1))
    (l : a < r) (v : r < a+L)
    (s : ∀ {i k}, a ≤ i → i < r → A k i r → A k i (a+L)) : False := by
  have same := (w.restrict (Nat.le_succ _)).trans p.down_same
  have z : ∀ {i k}, a ≤ i → i < r → F k i r → p.down k i (a+L) :=
    fun i j b => (w (Nat.lt_succ_self _)).mp (s i j ((same v).mpr b))
  have m : ¬F P a r := fun t =>
    ((p.right_iff (Nat.le_refl _)).mp (z (Nat.le_refl _) l t)).2.ne rfl
  obtain ⟨b,u,y,c,t,e⟩ := o v l p.bit m
  exact e ((p.right_iff (Nat.le_of_lt y)).mp (z (Nat.le_of_lt y) c t)).1

theorem Over.middle (h : Over A r d j) (p : Peak F (a+L) P a)
    (o : Ordered F) (pre : Same A p.down (a+L+1))
    (l : a < r) (v : r < a+L) (m : a+L ≤ r+d)
    (s : Slide A A a L (j+d-L+1)) : False := by
  have t := h.start
  apply p.no_cross o pre l v
  intro i k e w b
  have z := (h.prior.late t le_rfl w).mpr b
  exact s.across e (Nat.lt_trans w v) (by omega : a ≤ r+d-L) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : L ≤ r+d)])

end Table

end OmegaY.Normalization.Scale
