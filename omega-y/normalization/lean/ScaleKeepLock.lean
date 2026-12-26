import ScaleOldLock

/-!
Along a shared origin the distinguished terminal child remains last even for the earliest ancestor.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}
variable {w : Gate A} {plan : Plan w}
namespace PulledInterval
variable (p' : PulledInterval plan S F B c o p₀ n M L g i h t)
include p'
local notation "μ" => push w.a w.d
local notation "π" => pull w.a w.d

theorem early_close (m : Locked A o (μ i) (μ w.x)) (e : p₀ i = o (μ i))
    (u : j ≤ w.a) (v : Contains B j i) (b : p₀ j = p₀ i) (f : t = w.x) :
    LastIn B j w.x := by
  subst t
  rw [push_right (Nat.le_of_lt w.cut)] at m
  have x := p'.part.path
  have g := Nat.lt_of_le_of_lt u w.cut
  have p := (v.trans (.inr x)).to_touch g
  have old := p'.asm'.old_path u p
  have old' := (show Contains A j w.last from .inr old).earlier
    (.inr m.child.path) (u.trans (by have := p'.left;unfold push;split <;>omega))
  rw [p'.labels.left _ u,e] at b
  have z := m.ends old' b
  obtain ⟨K,y,h⟩ := m.highest
  have k : K.q < j := by
    by_contra l
    have w' := touch (root y.bit)
    have c' := (show Contains A j w.last from .inr old).earlier (.inr w') (Nat.le_of_not_lt l)
    have := p'.old.tags.along w.valid c' (w'.live w.valid)
    omega
  have c' := (p'.seg.branch p'.left (Nat.le_refl _)).mp
    (by rw [push_right (Nat.le_of_lt w.cut)];exact m.child : Child A (μ i) (μ w.x))
  obtain ⟨q,a⟩ := p'.high_end c' y
  have l := Nat.lt_of_lt_of_le k u
  have keep := map_left (a:=w.a) (d:=w.d) (valid y.bit)
    (by rw [Addr.size_eq (pos y.bit)];exact l)
  have r := Round.same (pushMono w.a w.d) (valid y.bit)
  rw [keep] at r
  have eq := q.unique r
  have t' : plan.K.q < w.a := by rw [eq];exact l
  have low := p'.no_lip a (p'.part.under.at_child p'.new.ord c' (Nat.le_refl _))
  have s : ¬plan.Seam := by
    intro sm
    have u' : plan.y = w.a → ¬plan.old.down (plan.K.lip w.a) w.a w.anchor :=
      fun h g => low h ((plan.old.down_same w.axis).mp g)
    have bit := ((plan.lower sm).1.hit u').resolve_right (fun f => t'.ne f.1)
    rw [plan.map_before t',eq,a] at bit
    have pk := y.change w.start.symm (Nat.lt_succ_self _)
    obtain ⟨b',j'⟩ := pk.unique plan.old
    rw [b',j'] at bit
    exact lt_irrefl _ ((plan.old.right_iff le_rfl).mp bit).2
  exact p'.asm'.dropped u (by rw [eq];exact k) (fun v => s (v.resolve_left
    (z.no_more plan u old)).1) old z


theorem through_anchor : Contains A w.anchor (μ i) := by
  have y := (p'.seg.prior.path' p'.before).mpr p'.stem
  rwa [push_at] at y

theorem locked (m : Locked A o (μ i) (μ t)) (e : p₀ i = o (μ i)) :
    Locked B p₀ i t := by
  refine ⟨(p'.seg.branch p'.left p'.right).mp m.child,p'.tag_same m e,?_⟩
  intro j v b
  have l := v.le
  have y := p'.before
  rcases Nat.lt_or_ge w.a j with u|u
  · have z := (p'.seg.prior.path' p'.before).mpr v
    rw [e,p'.labels.right _ u (by omega)] at b
    exact p'.seg.last u (v.le.trans (Nat.le_of_lt p'.part.lt)) p'.right (m.ends z b)
  have x : Contains A j w.a := (v.earlier p'.stem u).change p'.pre.symm (Nat.lt_succ_self _)
  have s := x.trans ((show Contains A w.a w.anchor from .inr p'.seg.stem).trans p'.through_anchor)
  have b' : o j = o (μ i) := by rwa [p'.labels.left j u,e] at b
  have z := (m.ends s b').ends (Nat.le_trans s.le (Nat.le_of_lt m.child.path.lt)) w.valid
    (x.trans (.inr plan.throughX))
  have g : w.x ≤ t := push_order.mp (by rw [push_right (Nat.le_of_lt w.cut)];exact z :
    μ w.x ≤ μ t)
  have f := Nat.le_antisymm p'.right g
  subst t
  exact p'.early_close m e u v b rfl
end PulledInterval

end Table

end OmegaY.Normalization.Scale
