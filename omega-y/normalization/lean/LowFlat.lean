import LowMarkerImage

/-!
Markers in the reduced frame give a parent chain at one physical
height. At its successor row this is an ordinary horizontal path.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}

theorem adjacent {F : Frame} (n : F.Normal) {u : F.Node} (h : Real u) :
    Below F (Row.bump (F.height u) 0) u := by
  refine ⟨h,Row.lt_bump _ _,?_⟩
  intro t ht
  obtain ⟨v,_,e,_⟩ := n.upper_step u t h ht
  rw [e,Row.B]
  exact Row.bump_mono_exponent _ (Nat.zero_le _)

theorem flat {F : Frame} (n : F.Normal) {u v : F.Node} (h : F.ParentPath u v)
    (e : F.height u = F.height v) :
    v = u ∨ Path F (Row.bump (F.height v) 0) v.1 u.1 := by
  induction h with
  | refl => exact .inl rfl
  | @cons x y t hp path ih =>
    have lt := P_height_le n.toOrdered hp
    have eq := le_antisymm (lt.trans_eq e) (path.height_le n.toOrdered)
    have leg : Leg F (Row.bump (F.height t) 0) y.1 x.1 := by
      refine ⟨x,y,rfl,rfl,hp,?_⟩
      rw [n.above_row hp,Row.B,eq,e,Row.jump_self]
    rcases ih eq with rfl|g
    · exact .inr (.one leg)
    exact .inr (.step g leg)

namespace Packet
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {w : Packet p B}
variable {u v t : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

theorem marked (ru : Real u) (h : BucketMem p.marked u.1.val (ref u)) (hp : (F).P u = some v) :
    ∃ t, Real t ∧ t.1.val = p.root.column ∧ (F).height t = (F).height u ∧
      (t = v ∨ Path F (Row.bump ((F).height t) 0) t.1 v.1) ∧
      Leg F (Row.bump ((F).height t) 0) v.1 u.1 := by
  obtain ⟨a,e,_⟩ := frame_node_of_cellAt p.restored_root
  have mk := p.markers_built
  rw [← e] at mk
  obtain ⟨l,b,rb,cb,_,path,ht⟩ :=
    (build_markers_real_member_iff_parentPath p.reduced_build mk ru).mp h
  have n := build_normal_of_success p.reduced_build
  refine ⟨b,rb,(congrArg Fin.val cb).trans (congrArg Ref.column e),ht.symm,?_⟩
  cases path with
  | refl => exact False.elim (l.ne (congrArg Fin.val cb.symm))
  | @cons x y t hy sub =>
    obtain rfl := Option.some.inj (hy.symm.trans hp)
    have eq := le_antisymm ((P_height_le n.toOrdered hy).trans_eq ht) (sub.height_le n.toOrdered)
    refine ⟨flat n sub eq,_,_,rfl,rfl,hy,?_⟩
    rw [n.above_row hy,Row.B,eq,ht,Row.jump_self]


theorem Maps.exclude (f : w.Maps u z) (c : u.1.val = p.root.column)
    (ru : Real u) {a : Row} (l : (F).height u < a) (r : a ≤ (G).height z) :
    ¬ Occurs F u.1 a := by
  rintro ⟨v,cv,_,e⟩
  have n := build_normal_of_success p.reduced_build
  apply (e.trans_gt l).not_ge
  refine column_le n cv ?_
  intro t ht
  obtain ⟨b,hp,_⟩ := n.upper_step u t ru ht
  obtain ⟨a⟩ := w.root_exists ru c
  obtain ⟨y,hy,_⟩ := frame_node_of_cellAt a.start_read
  have g := (w.state.start_preserved.mapNode_ref y).trans hy
  rw [e]
  apply lt_of_le_of_lt r
  rw [f.unique (.base a g),show (G).height (w.state.start_preserved.mapNode y) =
    a.target.row from congrArg Cell.row (root_cell a g)]
  exact w.state.root_endpoint_below_upper w.pos a hp ht

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Maps.exclude
