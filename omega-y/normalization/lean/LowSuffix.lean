import LowPrefix

/-!
# The exact nodes before and after the physical cut
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {a : Row} {i j k q : Nat}
local notation "I" => Frame.ofMountain p.initial
local notation "R" => Frame.ofMountain p.reduced

theorem suffix_mem {A : Mountain} {w : Cell} {u : (Frame.ofMountain A).Node}
    (n : (Frame.ofMountain A).Normal) :
    w ∈ upperSuffix A u ↔
      (Frame.ofMountain A).height u < w.row ∧
      ∃ v : (Frame.ofMountain A).Node, v.1 = u.1 ∧ (Frame.ofMountain A).cell v = w := by
  rw [upperSuffix,List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,e⟩
    rw [List.getElem?_drop,Array.getElem?_toList] at e
    obtain ⟨lt,t⟩ := Array.getElem?_eq_some_iff.mp e
    let v : (Frame.ofMountain A).Node := ⟨u.1,⟨_,lt⟩⟩
    have g : (Frame.ofMountain A).cell v = w := t
    refine ⟨?_,v,rfl,g⟩
    rw [← g]
    apply n.rows_strict u.1
    exact Fin.lt_def.mpr (show u.2.val < u.2.val + 1 + i by omega)
  rintro ⟨l,⟨y,r⟩,c,e⟩
  dsimp only at c
  subst y
  rw [← e] at l
  have lt : u.2.val < r.val := (n.rows_strict u.1).lt_iff_lt.mp l
  refine ⟨r.val - (u.2.val + 1),?_⟩
  rw [List.getElem?_drop,Nat.add_sub_of_le lt,Array.getElem?_toList,
    Array.getElem?_eq_getElem r.isLt,e.symm]
  rfl

theorem edge_suffix {A : Mountain} (n : (Frame.ofMountain A).Normal)
    (u : (Frame.ofMountain A).Node) (l : (Frame.ofMountain A).height u < a) :
    Edge (Frame.ofMountain A) a i u.1.val ↔ 1 < a ∧
      ∃ c ∈ upperSuffix A u, c.row = a ∧ c.left.map Ref.column = some i := by
  rw [edge_iff n]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,cv,rfl,g⟩
    exact ⟨_,(suffix_mem n).mpr ⟨l,v,Fin.ext cv,rfl⟩,rfl,g⟩
  rintro ⟨c,h,rfl,g⟩
  obtain ⟨_,v,r,e⟩ := (suffix_mem n).mp h
  exact ⟨v,congrArg Fin.val r,congrArg Cell.row e,by rwa [e]⟩

namespace Cut

theorem n (p : Preparation front last) : (Frame.ofMountain p.initial).Normal := build_normal_of_success p.initial_build
theorem l (p : Preparation front last) : (Frame.ofMountain p.reduced).Normal := build_normal_of_success p.reduced_build

theorem share (p : Preparation front last) :
    Shared p.initial p.reduced front.length :=
  fun _ h => build_changed_last_preserves_prefix p.initial_build p.reduced_build h

theorem height (g : RootGeometry p) : (I).height g.topNode = p.lastTop.row :=
  congrArg Cell.row g.top_cell

theorem root_col (g : RootGeometry p) : g.rootNode.1.val = p.root.column :=
  congrArg Ref.column g.root_ref

theorem top_leg (g : RootGeometry p) :
    Leg (I) p.lastTop.row g.rootNode.1 g.topNode.1 :=
  ⟨g.lower,g.rootNode,rfl,(upper_spec g.lower_upper).1.symm,g.lower_parent,
    (aboveHeight_of_upper g.lower_upper).trans (height g)⟩

theorem edge (g : RootGeometry p) : Edge (I) p.lastTop.row p.root.column front.length :=
  ⟨_,_,root_col g,g.top_column,top_leg g⟩

theorem root_below (g : RootGeometry p) : Below (I) p.lastTop.row g.rootNode :=
  (parent_below (n p) g.lower_parent
    ((aboveHeight_of_upper g.lower_upper).trans (height g))).2

theorem side (h : 1 < last) (g : RootGeometry p)
    (b : p.lastTop.row ≤ a) :
    Edge (R) a i front.length ↔ Edge (I) a i p.root.column := by
  obtain ⟨w,refw,v,e⟩ := p.reduced_exact_root_suffix h g
  have c : w.1.val = front.length := (congrArg Ref.column refw).trans g.lower_column
  have hw : (R).height w = (I).height g.lower := (congrArg Cell.row v).trans (decCell_row _)
  have r := edge_suffix (l p) w (hw.trans_lt (g.lower_lt_top.trans_le b)) (i:=i)
  have r' := edge_suffix (n p) g.rootNode ((root_below g).lt.trans_le b) (i:=i)
  rw [c,e] at r
  rw [root_col g] at r'
  exact r.trans r'.symm
end Cut

end OmegaY.Normalization.Low
