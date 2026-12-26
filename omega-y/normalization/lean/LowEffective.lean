import LowPacket

/-!
Images of all real positions of the reduced frame. A direct edge
to the right of the cut preserves its parent and its jump.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}

namespace Packet
variable {w : Packet p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

inductive Maps (w : Packet p B) (u : (Frame.ofMountain p.reduced).Node)
    (z : (Frame.ofMountain B).Node) : Prop
  | fixed (lt : u.1.val < p.root.column) (same : ref z = ref u)
  | base (a : w.Root u) (same : ref z = a.reference)
  | copied (lt : p.root.column < u.1.val) (a : w.Copy u) (same : ref z = a.outputRef)

theorem Maps.address (s : w.Maps u z) : z.1.val = push p.root.column w.off u.1.val := by
  cases s with
  | fixed lt e => rw [push,if_pos lt]; exact congrArg Ref.column e
  | base a e =>
    rw [a.source_column,push,if_neg (lt_irrefl _)]
    exact (congrArg Ref.column e).trans (a.reference_column.trans w.boundary)
  | copied lt a e =>
    rw [push,if_neg (not_lt_of_ge lt.le)]
    exact (congrArg Ref.column e).trans a.source_column

theorem Maps.unique (s : w.Maps u z) (t : w.Maps u r) : z = r := by
  apply Executable.ref_injective
  cases s with
  | fixed l a =>
    cases t with
    | fixed _ b => exact a.trans b.symm
    | base q _ => exact (l.ne q.source_column).elim
    | copied h _ _ => exact (lt_asymm l h).elim
  | base q a =>
    cases t with
    | fixed h _ => exact (h.ne q.source_column).elim
    | base o b => exact a.trans (((q.unique o w.state.start_valid).1).trans b.symm)
    | copied h _ _ => exact (h.ne q.source_column.symm).elim
  | copied l q a =>
    cases t with
    | fixed h _ => exact (lt_asymm l h).elim
    | base o _ => exact (l.ne o.source_column.symm).elim
    | copied _ o b => exact a.trans (((q.unique o).1).trans b.symm)

theorem copy_cell (a : w.Copy u) (e : ref z = a.outputRef) :
    (G).cell z = a.read.outputCell := by
  have h := Canonical.cellAt_of_frame_node B z
  rw [e] at h
  exact Except.ok.inj (h.symm.trans a.output_read)

theorem fixed_cell (w : Packet p B) (e : ref z = ref u) :
    (G).cell z = (F).cell u := by
  have same := Executable.ref_injective _ (e.trans (w.preserved.mapNode_ref u).symm)
  rw [same,w.preserved.mapNode_cell]

theorem root_cell (a : w.Root u) (e : ref z = a.reference) :
    (G).cell z = a.target := by
  have h := Canonical.cellAt_of_frame_node B z
  rw [e] at h
  exact Except.ok.inj (h.symm.trans
    ((cellAt_eq_of_column_eq (w.state.start_preserved _ (show a.reference.column < w.start.size by
      rw [a.reference_column,w.state.start_size]; omega))).trans a.start_read))

theorem Maps.band (s : w.Maps u z) {K : Nat} (k : MountainKeyDimension p.initial K) :
    ((G).height z).coeff K = ((F).height u).coeff K := by
  cases s with
  | fixed _ e => rw [Frame.height,fixed_cell w e]; rfl
  | copied _ a e =>
    rw [Executable.ref_injective _ (e.trans a.keyNode_ref.symm)]
    exact effective_band w.pos k a _ a.keyNode_ref
  | base a e =>
    rw [Frame.height,root_cell a e]
    cases a with
    | highTail a => exact congrArg (fun b => Row.coeff b K) a.target_row
    | selected a =>
      have jump := (Row.jump_le_of_lt_bump a.target_lower a.target_below).trans
        (cap_degree w.pos k a.cap_top)
      exact (Row.jump_le_iff.mp jump K le_rfl).symm

theorem Maps.real (s : w.Maps u z) (ru : Real u) : Real z := by
  cases s with
  | fixed _ e =>
    have i : z.2.val = u.2.val := congrArg Ref.index e
    change 0 < z.2.val
    rw [i]
    exact ru
  | copied _ a e =>
    have i : z.2.val = a.keyNode.2.val := congrArg Ref.index (e.trans a.keyNode_ref.symm)
    change 0 < z.2.val
    rw [i]
    exact a.keyNode_real ru
  | base a e =>
    have l : (F).height u ≤ (G).height z := by
      rw [show (G).height z = a.target.row from congrArg Cell.row (root_cell a e)]
      cases a with
      | highTail a => exact a.target_row.ge
      | selected a => exact a.target_lower
    have pos := Row.zero_lt_one.trans_le
      ((one_le_height (build_normal_of_success p.reduced_build).toOrdered ru).trans l)
    by_contra fail
    have i : z.2.val = 0 := by unfold Real at fail; omega
    have hi : z.2 = ⟨0,by have := w.normal.length_ge_two z.1; omega⟩ := Fin.ext i
    change 0 < ((G).cells z.1 z.2).row at pos
    rw [hi,w.normal.phantom] at pos
    exact lt_irrefl (0:Row) pos

theorem Maps.top (s : w.Maps u z) (ru : Real u) (l : p.root.column < u.1.val)
    (h : (F).upper u = none) : (G).upper z = none := by
  cases s with
  | fixed h _ => exact (lt_asymm l h).elim
  | base a _ => exact (l.ne a.source_column.symm).elim
  | copied _ a e =>
    have one : (G).value z = 1 :=
      (congrArg Cell.value (copy_cell a e)).trans (a.top_of_source_top w.pos h).2
    cases hz : (G).upper z with
    | none => rfl
    | some v =>
      have lt := w.normal.upper_nontrivial _ _ ((Maps.copied l a e).real ru) hz
      omega

theorem copy_exists (w : Packet p B) (r : p.root.column < u.1.val) :
    ∃ z, w.Maps u z := by
  obtain ⟨a⟩ := w.state.prior_effective_occurrence w.history w.pos r u.1.isLt
  exact ⟨_,.copied r a a.keyNode_ref⟩

theorem parent_exists (w : Packet p B) (l : p.root.column < u.1.val) (a : w.Copy u) (e : ref z = a.outputRef)
    (h : (F).P u = some v) :
    ∃ r, w.Maps v r ∧ RawRefEdge B (ref z) (ref r) := by
  rw [e]
  rcases lt_trichotomy v.1.val p.root.column with low | atRoot | high
  · obtain ⟨edge,_⟩ := w.state.recorded_fixed_parent w.history w.pos h l u.1.isLt low a
    exact ⟨_,.fixed low (w.preserved.mapNode_ref v),by rw [w.preserved.mapNode_ref]; exact edge⟩
  · obtain ⟨b,edge⟩ := w.state.recorded_root_parent_exists w.history w.pos
      w.run h atRoot u.1.isLt a
    obtain ⟨t,ht,_⟩ := Canonical.frame_node_of_cellAt b.start_read
    have er := (w.state.start_preserved.mapNode_ref t).trans ht
    exact ⟨_,.base b er,by rw [er]; exact edge⟩
  · obtain ⟨b⟩ := w.state.prior_effective_occurrence w.history w.pos high v.1.isLt
    refine ⟨_,.copied high b b.keyNode_ref,?_⟩
    rw [b.keyNode_ref]
    exact w.state.recorded_effective_parent w.history w.pos h high u.1.isLt a b

theorem Maps.edge (s : w.Maps u z) (l : p.root.column < u.1.val) (h : (F).P u = some v) :
    ∃ r, w.Maps v r ∧ (G).P z = some r ∧
      Row.jump ((G).height z) ((G).height r) = Row.jump ((F).height u) ((F).height v) := by
  have ru := (parent_below (build_normal_of_success p.reduced_build) h rfl).1.real
  have rz := s.real ru
  cases s with
  | fixed h _ => exact (lt_asymm l h).elim
  | base a _ => exact (l.ne a.source_column.symm).elim
  | copied _ a e =>
    obtain ⟨r,hr,edge⟩ := w.parent_exists l a e h
    exact ⟨r,hr,(w.normal.rawParent_eq_P rz).symm.trans (edge.rawParent rfl rfl),w.pull_jump a e h edge⟩

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Maps.edge
