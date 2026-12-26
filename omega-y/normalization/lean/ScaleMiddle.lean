import ScaleFixedPre

/-!
Between anchor and projection, every mapped old interval stays below the fixed upper endpoint.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w L : Nat}
  {K J H P k l : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
namespace Segment
variable (v' : Segment A B a L x K y)
include v'
local notation "μ" => push a L
theorem early_path (l : i ≤ a) (u : a < t) (w : t < x) (b : Touch B i t) :
    Touch A i (μ t) := by
  have t' := v'.valid.interval v'.root u (Nat.le_of_lt w)
  have z := (v'.prior.path w).mpr t'
  rw [push_at] at z
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact v'.stem.trans z
  exact ((b.earlier t' l).change v'.pre.symm v'.cut).trans (v'.stem.trans z)

theorem middle (h : Mark A d i J) (l : i ≤ a) (u : a < t) (w : t < x)
    (b : Touch B i t) (g : Child B i t → TallAt B i (renew d i J) t) :
    AtDesc B d i J t := by
  have z := h.parent.path.lt
  have e := Nat.lt_of_lt_of_le z l
  have p := v'.early_path l u w b
  have n : ¬LastIn A i (μ t) := by
    have t' := v'.valid.interval v'.root u (Nat.le_of_lt w)
    have f := (v'.prior.path w).mpr t'
    rw [push_at] at f
    have m : Touch A i (x+L) := by
      rcases Nat.eq_or_lt_of_le l with rfl|l
      · exact v'.stem.trans v'.target
      exact ((b.earlier t' l).change v'.pre.symm v'.cut).trans (v'.stem.trans v'.target)
    exact fun y => y (v'.original.interval m (by have := p.lt;omega)
      (by rw [push_right (Nat.le_of_lt u)];omega))
  have g' := Nat.lt_of_le_of_lt l v'.cut
  refine ⟨fun c _ => g c,?_,?_⟩
  · intro k f m
    exact False.elim (n (h.face p (v'.prior.left_bit w e f)
      (fun t => m (v'.prior.left_ref u w l (Nat.lt_of_le_of_lt (le f) e)
        (by have := v'.stem.lt;omega) t))).1)
  intro P j k c t' f r m
  have f' := (v'.prior.edge w).mpr f
  have z' := map_left (d:=L) (Table.valid c) (show (P.tip d 0).size ≤ a from e)
  have h₀ := (v'.pre g').mp c
  have old := h.old h₀ (t'.trans (show j ≤ μ j by unfold push;split <;>omega)) p f'
    (r.trans (map_up (pushMono _ _) _)) (upper_gap (Table.valid f.bit) (h.zero h₀).valid l m)
  refine ⟨le_antisymm ((map_up (pushMono a L) k).trans_eq old.1) r,?_,?_⟩
  · intro g
    exact False.elim (n (old.2.1 (fun t => g (t.change v'.pre g'))).1)
  intro g
  have t0 := v'.prior.move_tall w g
  rw [z'] at t0
  obtain ⟨q,p'⟩ := old.2.2 t0
  exact ⟨fun y => q ((v'.live (Nat.le_of_lt u) w).mpr y),
    v'.top_at u w (by rw [z']; exact p') b⟩
end Segment
theorem Assembly.before_cut {w : Gate A} {plan : Plan w} (h : Assembly plan S F B c)
    (v : Shortest A w.a w.m w.last) (f : Mark A d i J)
    (l : i ≤ w.a) (u : t < w.x) (p : Touch B i t) : AtDesc B d i J t := by
  have y := h.segment v
  rcases Nat.lt_or_ge w.a t with g|g
  case inr => exact y.front f g p
  apply y.middle f l g u p
  intro z
  rcases Nat.eq_or_lt_of_le l with eq|e
  · subst i
    have x := w.controller (z.change h.pre.symm u) (Nat.lt_of_lt_of_le u w.stop)
    exact ⟨_,_,(h.pre u).mpr x,f.below plan.active,.inl rfl⟩
  exact False.elim (z.last e (y.valid.interval y.root g (Nat.le_of_lt u)))

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Assembly.before_cut
