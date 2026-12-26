import TallAnchor

/-!
When a high event first appears at the last column, the predecessor
has a path from the top of the root at its next ω-jump. This particular
path can be repeated through arbitrarily many blocks.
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
variable {d : Nat}

def Rise (p : Preparation front last) : Prop :=
  ∃ u : (Frame.ofMountain p.reduced).Node, Real u ∧ u.1.val = p.root.column ∧
    (Frame.ofMountain p.reduced).upper u = none ∧
    Walk (Frame.ofMountain p.reduced)
      (Row.bump ((Frame.ofMountain p.reduced).height u) 1) p.root.column front.length

theorem Short.bump_left (s : Short a) : Short (Row.bump a 1) := by
  intro t lt
  rw [Row.coeff_bump_high lt]
  exact s t lt

theorem top_below {F : Frame} {u : F.Node} (r : Real u) (g : F.upper u = none) (d : Nat) :
    Below F (Row.bump (F.height u) d) u := by
  refine ⟨r,Row.lt_bump _ _,?_⟩
  intro v hv
  rw [g] at hv
  contradiction

theorem first_rise (pos : 1 < last) (g : RootGeometry p)
    (d : Supported (R) 1) (t : ¬ Short p.lastTop.row) : Rise p := by
  have l := (Cut.root_col g).trans_lt p.root_before_last
  obtain ⟨u,b⟩ := (Cut.share p).twin l
  have cu := b.column.trans (Cut.root_col g)
  have ru : Real u := by
    unfold Real
    rw [show u.2.val = g.rootNode.2.val from congrArg Ref.index b.addr]
    exact g.root_real
  have top : (I).upper g.rootNode = none := by
    cases e : (I).upper g.rootNode with
    | none => rfl
    | some v =>
      have left : v.1.val < front.length := (congrArg Fin.val (upper_spec e).1).trans_lt l
      obtain ⟨r,vr⟩ := (Cut.share p).twin left
      exact False.elim (t ((show Short ((R).height r) from d _).mono
        (((Cut.root_below g).barrier _ e).trans_eq vr.height.symm)))
  have ut : (R).upper u = none := by
    cases e : (R).upper u with
    | none => rfl
    | some v =>
      obtain ⟨cv,iv⟩ := upper_spec e
      obtain ⟨r,vr⟩ := (shared_symm (Cut.share p)).twin
        ((congrArg Fin.val cv).trans_lt (cu.trans_lt p.root_before_last))
      have er : (I).upper g.rootNode = some r := upper_of_refs rfl
        (vr.addr.trans ((congrArg₂ Ref.mk (congrArg Fin.val cv) iv).trans
          (congrArg (fun f : Ref => Ref.mk f.column (f.index+1)) b.addr)))
      rw [top] at er
      contradiction
  refine ⟨u,ru,cu,ut,?_⟩
  have low := (show Short ((R).height u) from d _).bump_left
  have lt : Row.bump ((R).height u) 1 < p.lastTop.row := lt_of_not_ge fun v => t (low.mono v)
  apply (Cut.lower_walk pos g lt).mpr
  exact ⟨_,_,Cut.root_col g,g.top_column,(Path.one (Cut.top_leg g)).descend (Cut.n p)
    ⟨_,rfl,by rw [b.height]; exact top_below g.root_real top 1,1,by rw [b.height]⟩ lt⟩

theorem high_last (pos : 1 < last)
    (d : Supported (R) 1) (t : ¬ Supported (I) 1) : Rise p := by
  obtain ⟨g⟩ := p.root_geometry pos
  apply first_rise pos g d
  intro e
  apply t
  intro u
  have l : u.1.val < front.length+1 := u.1.isLt.trans_eq (by
    change p.initial.size = _
    simp [build_size p.initial_build])
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with c|c
  · exact e.mono (Cut.before_height g c)
  obtain ⟨v,h⟩ := (Cut.share p).twin c
  exact (show Short ((R).height v) from d _).mono h.height.ge

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.high_last
