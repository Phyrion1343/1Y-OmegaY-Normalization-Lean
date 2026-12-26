import LowMotion

/-!
Exhaustion of events inside a complete block, including those in the
temporary last column. The certificate keeps the actual loop state.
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

variable {j : Nat}
def Filled (w : Packet p B) (j : Nat) (e : RealStoredEdge (Frame.ofMountain B)) : Prop :=
  ∃ packet : CopiedNodeOrigin p B e.upper, packet.sourceColumn = j ∧
    packet.block = w.k+1 ∧ packet.start = w.start ∧ packet.references = w.refs ∧
    FillUpperOrigin packet.data ((Frame.ofMountain B).cell e.upper)

theorem classify (w : Packet p B) (edge : RealStoredEdge (G))
    (hRight : p.root.column < j) (hSourceBound : j < p.reduced.size)
    (hCoordinate : edge.lower.1.val = j + w.off) :
    (∃ u v : (F).Node, u.1.val = j ∧ (F).P u = some v ∧ w.Maps u edge.lower) ∨
      w.Filled j edge := by
  let node := edge.upper
  have hUpperColumn := congrArg Fin.val (upper_spec edge.upper_eq).1
  obtain ⟨before,column,state,history,hCopy,hPreserved,_⟩ :=
    w.history.column_with_history hRight hSourceBound
  have hBeforeSize : before.size = node.1.val :=
    state.size_eq.trans (hUpperColumn.trans hCoordinate).symm
  obtain ⟨actual, hActual, _, _, _, _, afterState, _⟩ := state.copy_next w.pos hSourceBound
  have heColumn : actual = column := Except.ok.inj (hActual.symm.trans hCopy)
  subst actual
  have afterHistory := history.push state hCopy
  have hColumnRead : B[node.1.val]? = some column := by
    rw [← hBeforeSize]
    exact hPreserved.column_read (by simp)
  obtain ⟨nodes, hNodes, hTargetRead⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node B node)
  have heNodes : nodes = column := Option.some.inj (hNodes.symm.trans hColumnRead)
  subst nodes
  obtain ⟨d,hNoPremature,hParentPower,hParentLow⟩ := state.column_data w.pos hSourceBound
  have hFrozen : p.reduced[j]? = some d.sources :=
    (state.base_ambient j hSourceBound).symm.trans d.source_column
  obtain ⟨origin⟩ := d.copyColumn_cell_origin hCopy hTargetRead
  let packet : CopiedNodeOrigin p B edge.upper := {
    block := w.k+1
    block_pos := Nat.succ_pos w.k
    start := w.start
    references := w.refs
    before := before
    column := column
    sourceColumn := j
    source_right := hRight
    source_bound := hSourceBound
    state := state
    history := history
    after_state := afterState
    after_history := afterHistory
    preserved := hPreserved
    start_run := by simp only [Nat.add_sub_cancel]; exact w.run
    data := d
    source_read := hFrozen
    copy_run := hCopy
    target_column := hBeforeSize
    column_read := hColumnRead
    node_read := hTargetRead
    origin := origin }

  have hLowerAt : packet.column[edge.lower.2.val]? = some ((Frame.ofMountain B).cell edge.lower) := by
    obtain ⟨nodes, hNodes, hRead⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node B edge.lower)
    have hSame : nodes = packet.column := Option.some.inj (hNodes.symm.trans
      (by
        change B[edge.lower.1.val]? = some packet.column
        rw [← hUpperColumn]
        exact packet.column_read))
    exact hSame ▸ hRead
  have hUpperAt : packet.column[edge.lower.2.val + 1]? = some ((Frame.ofMountain B).cell edge.upper) := by
    rw [← (upper_spec edge.upper_eq).2]
    exact packet.node_read
  rcases d.adjacent_effective_or_fill hParentPower hParentLow hNoPremature
      packet.copy_run hLowerAt hUpperAt with hEffective | hFill
  · obtain ⟨certificate⟩ := hEffective
    obtain ⟨source, copy, hSourceColumn, hRef⟩ := packet.effective_adjacent_source edge
      w.normal.toOrdered certificate
    exact Or.inl ⟨_,_,hSourceColumn,
      ((build_normal_of_success p.reduced_build).rawParent_eq_P source.lower_real).symm.trans
        source.parent_eq, .copied (hSourceColumn ▸ hRight) (copy.extend packet.preserved) hRef⟩
  · exact Or.inr ⟨packet,rfl,rfl,rfl,rfl,hFill⟩

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.classify
