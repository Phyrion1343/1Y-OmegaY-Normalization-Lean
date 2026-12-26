import ScaleLastGap

/-!
Edges on both sides of the highest parent of the projected column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e : Nat}
  {K J H P k L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {w : Gate A} {plan : Plan w}
namespace Assembly
variable (h : Assembly plan S F B c) (v' : Shortest A w.a w.m w.last)
  (f : Mark A d i J) (l : i ≤ w.a) (p' : Touch B i w.x)
include h v' f l p'
local notation "μ" => push w.a w.d
theorem earlier_old (b : B (P.tip d 0) d i) (u : i ≤ j) (e : Edge B j w.x k)
    (s : j ≤ plan.y) (n : ¬Top B w.x (P.tip d 0)) (r : P.tip d 0 ≤ k) (q : k < P.tip i 0) :
    k = P.tip d 0 ∧ Edge B d i (P.tip d 0) ∧ ¬TallAt B j (P.tip d 0) w.x := by
  have y := h.segment v'
  have g := l.trans_lt w.cut
  have c := f.parent.change h.pre g
  have y' := y.peak.left
  have b' := (h.pre g).mp b
  have t := (y.peak.high e.bit).1
  have o : P.tip i 0 ≤ plan.K := by
    apply le_of_not_gt
    intro v
    have m := (r.trans t).eq_of_not_lt fun w => h.last_gap v' f l p' b' (u.trans s) w v
    exact n ⟨_,m.symm ▸ y.peak⟩
  have z := s.lt_of_ne fun a => by
    subst j;exact q.not_ge (o.trans_eq (e.unique y.peak.edge).symm)
  have j' := z.trans y'
  have t' := (y.peak.before z).mp e.bit
  have w' := (show Contains B i w.x from .inr p').earlier (.inr (touch e.bit)) u
  have s' := c.interval_loc h.valid b u (loc e.bit) r q
  have m := f.available w.valid (w'.change h.pre.symm j')
    ((touch ((h.pre y').mp t'.1)).live w.valid) ((h.pre y').mp (lower t'.1 s' r))
  obtain ⟨k₀,v⟩ := (touch t'.1).edge
  have v'₀ : k₀ < P.tip i 0 := lt_of_not_ge fun b =>
    q.not_ge (e.high ((y.peak.before z).mpr
      ⟨lower v.bit ((h.pre.loc j').mpr m) b,o⟩))
  have p := h.valid.interval p' (u.trans_lt z) y'.le
  have a' := (h.before_cut v' f l y' p).old b u v (r.trans (v.high t'.1)) v'₀
  have y₀ := (touch y.peak.bit).live h.valid
  exact ⟨le_antisymm ((v.high t'.1).trans_eq a'.1) r,
    Classical.byContradiction fun g => (a'.2.1 g).1.leaf (.inr p) y₀,
    fun g => (a'.2.2 (g.earlier h.valid z y'.le)).1 y₀⟩

theorem later_old (b : B (P.tip d 0) d i) (u : i ≤ j) (e : Edge B j w.x k)
    (s : plan.y < j) (n : ¬Top B w.x (P.tip d 0)) (r : P.tip d 0 ≤ k) (q : k < P.tip i 0) :
    k = P.tip d 0 ∧ Edge B d i (P.tip d 0) ∧ ¬TallAt B j (P.tip d 0) w.x := by
  have y := h.segment v'
  have g := l.trans_lt w.cut
  have w' := f.parent.path.lt.trans_le l
  have z := map_left (d:=w.d) (Table.valid b) (show (P.tip d 0).size ≤ w.a from w')
  have e' := y.end_edge s e
  have b' := (h.pre g).mp b
  have t := f.old b' (Nat.le_trans u (show j ≤ μ j by unfold push;split <;>omega))
    (h.old_path l p') e' (r.trans (map_up (pushMono _ _) _))
    (upper_gap (Table.valid e.bit) (f.zero b').valid l q)
  have p := le_antisymm ((map_up (pushMono _ _) _).trans_eq t.1) r
  subst k
  have n' : ¬Top A w.last (P.tip d 0) := fun a =>
    n (y.top_end e.bit (by rw [z];exact a))
  refine ⟨rfl,Classical.byContradiction fun z => n' (t.2.1 (fun m => z (m.change h.pre g))).2,?_⟩
  intro m
  obtain ⟨b0,k0,v0,w0,z0,y0⟩ := m.direct h.valid
  rcases w0 with eq|a'
  · subst b0;exact y0.not_ge (e.high z0)
  have v1 : TallAt B j (P.tip d 0) b0 := .here z0 y0
  have v2 := y.prior.move_tall a'.lt v1
  rw [z] at v2
  have a : Touch A (μ b0) w.last := by
    rcases Nat.lt_or_ge b0 w.a with r0|r0
    · rw [push_left r0];exact h.old_path (Nat.le_of_lt r0) a'
    exact (y.end_path r0).mpr a'
  exact n' (t.2.2 (v2.trans (.inr a))).2
end Assembly

end Table

end OmegaY.Normalization.Scale
