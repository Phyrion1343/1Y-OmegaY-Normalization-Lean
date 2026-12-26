import ScaleFrontTop

/-!
Conditions on an earlier mark held in place throughout a split.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

structure FixedMark (A B : Table) (d i : Nat) (J : Addr) (a : Nat) (H : Addr) (x : Nat) : Prop where
  prev : Mark A d i J
  ord : Ordered A
  div : Division A B a H x
  holds : Contains A i a
  static : Static A a H
  above : i = a → renew d i J < H
  avoids : ∀ ⦃P⦄, A (Addr.tip P d 0) d i → Addr.tip P d 0 < H → H < Addr.tip P i 0 → False
  off : OffPeak A d i x

namespace FixedMark
variable (w : FixedMark A B d i J a H x)
include w
theorem left : i ≤ a := w.holds.le
theorem first : d < i := w.prev.parent.path.lt
theorem lt_a : d < a := Nat.lt_of_lt_of_le w.first w.left
theorem start : i < a+1 := Nat.lt_succ_of_le w.left
theorem parent : Child B d i := w.prev.parent.change w.div.same w.start
theorem live_a : Live A a := w.div.high.1.path.live w.ord
theorem past (l : a < t) (u : t ≤ x) : Touch A i t :=
  (w.holds.trans (.inr (w.div.high.1.earlier w.ord l u).path)).to_touch (Nat.lt_of_le_of_lt w.left l)
theorem reaches : Touch B i (a+1) :=
  ((w.holds.change w.div.same (Nat.lt_succ_self _)).trans (.inr w.div.clone.path)).to_touch w.start
theorem reach_later (l : a < t) (u : t ≤ x) : Touch B i (t+1) :=
  w.reaches.trans (w.div.path l u)

theorem mark_high (b : A (P.tip d 0) d i) : TallAt A i (P.tip i 0) x := by
  rcases Nat.eq_or_lt_of_le w.left with l|l
  · have z := w.above l
    have u := (w.prev.at_renew b).trans z.le
    subst i;exact w.div.high.1.lower_key u
  have q := w.prev.grows.tall w.ord (w.holds.to_touch l) w.live_a
  exact (q.lower_key (w.prev.at_renew b)).trans (.inr w.div.high.1.path)

theorem end_not_top (b : A (P.tip d 0) d i) (v : ¬Risk A (x+1) (P.tip i 0)) : ¬ Top A x (P.tip i 0) :=
  w.off b ⟨w.mark_high b,fun z => v z⟩

theorem early_last (l : a < t) (u : t ≤ x) (e : LastIn A i t) : LastIn B i (t+1) := by
  rcases Nat.eq_or_lt_of_le u with t'|t'
  · subst t;exact fun b => e ((w.div.later_path w.left (Nat.lt_succ_self _)).mp b)
  exact False.elim (e (w.past (Nat.lt_succ_of_lt l) t'))

theorem through_clone (v : Contains B (a+1) t) (l : t ≤ x+1) : OffPeak B d i t := by
  intro P b e p
  have f := (w.div.same w.start).mp b
  have u : t = x+1 := by
    have g' := e.1.earlier w.div.valid w.start v.le
    have h := g'.trans (.inr w.div.end_path)
    exact Nat.le_antisymm l (Nat.le_of_not_lt fun z => e.2 ⟨_,z,h⟩)
  subst t
  apply w.off f ⟨w.mark_high f,?_⟩ (w.div.original_peak w.ord w.div.left (Nat.le_refl _) w.left rfl p)
  rintro ⟨j,z,v⟩
  exact e.2 ⟨_,Nat.succ_le_succ z,(w.div.later_high w.left z (w.prev.zero f).valid (Nat.succ_le_succ w.left)).mpr v⟩

theorem link_bound (b : A k d i) (e : i = a) : B k a (a+1) := by
  have v := w.prev.label
  have t := w.above e
  rw [renew_map (valid v.bit) v.le w.first.le] at t
  have u := ((v.high b).trans (map_up (pushMono _ _) J)).trans t.le
  rw [e] at b
  exact Table.lower w.div.link ((w.div.same.loc (Nat.lt_succ_self _)).mpr
    (Loc.of_bit (root b))) u

theorem equality (b : A (P.tip d 0) d i) (e : H = P.tip d 0) : Edge A d i (P.tip d 0) := by
  refine ⟨b,fun ⦃_⦄ c => le_of_not_gt fun y => ?_⟩
  have t := w.static
  rw [e] at t
  exact t rfl ⟨_,_,c,y,w.holds⟩
end FixedMark

end Table

end OmegaY.Normalization.Scale
