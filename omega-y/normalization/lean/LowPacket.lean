import LowCode

/-!
An entire physical block, including its temporary last column.
The frame of a complete loop run is normal, since it is preserved in
the graph after one more copy. No condition on the number of copies.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}

theorem block_normal (p : Preparation front last) (pos : 1 < last) (k : Nat) :
    (Frame.ofMountain (p.physicalBlock pos k)).Normal := by
  have d := p.expandDiagram_of_blocks pos (Nat.succ_pos k) (p.physicalBlock_run pos (k+1))
  have n := expandDiagram_normal (build_success_legal p.initial_build) d
  exact p.blocks_normal_of_left_recognition pos (p.physicalBlock_run pos k)
    (p.physicalBlock_preserved_next_graph pos k) n.toOrdered fun _ _ _ r e =>
      (n.rawParent_eq_P r).symm.trans e

structure Packet (p : Preparation front last) (B : Mountain) where
  pos : 1 < last
  k : Nat
  start : Mountain
  refs : List Ref
  before : start = p.physicalBlock pos k
  after : B = p.physicalBlock pos (k+1)
  state : DynamicBlockState p (k+1) start refs p.reduced.size B
  history : CopyRunHistory p (k+1) start refs p.reduced.size B

namespace Packet
theorem exists_run (p : Preparation front last) (pos : 1 < last) (k : Nat) :
    ∃ w : Packet p (p.physicalBlock pos (k+1)), w.k = k := by
  obtain ⟨refs,_,_,s,h⟩ := p.physicalBlock_step_history pos k
  exact ⟨⟨pos,k,_,refs,rfl,rfl,s,h⟩,rfl⟩

variable (w : Packet p B)
def off : Nat := (w.k+1) * (p.reduced.size - 1 - p.root.column)
theorem off_eq : w.off = (w.k+1) * (front.length - p.root.column) := by
  rw [off,p.reduced_block_width]
theorem boundary : w.start.size - 1 = p.root.column + w.off := by
  rw [w.state.start_size,off]
  omega
theorem size : B.size = p.reduced.size + w.off := w.state.size_eq

theorem run :
    (forIn (List.range w.k) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok w.start :=
  (p.physicalBlock_run w.pos w.k).trans (congrArg Except.ok w.before.symm)

include w in
theorem normal : (Frame.ofMountain B).Normal := by
  rw [w.after]
  exact block_normal p w.pos _
include w in
theorem preserved : PreservesColumns p.reduced B := w.state.base_ambient

abbrev Copy (w : Packet p B) (u : (Frame.ofMountain p.reduced).Node) :=
  EffectiveCopyOccurrence p (w.k+1) w.start w.refs u B
abbrev Root (w : Packet p B) (u : (Frame.ofMountain p.reduced).Node) :=
  EffectiveRootEndpoint p w.start w.refs u B

include w in
theorem raw : (Frame.ofMountain B).RawRowGeometry :=
  (w.state.raw_invariants_of_start_run w.history w.pos w.run).1

theorem pull_jump {u v : (Frame.ofMountain p.reduced).Node}
    (a : w.Copy u) {z r : (Frame.ofMountain B).Node}
    (fz : ref z = a.outputRef) (h : (Frame.ofMountain p.reduced).P u = some v)
    (edge : RawRefEdge B (ref z) (ref r)) :
    Row.jump ((Frame.ofMountain B).height z) ((Frame.ofMountain B).height r) =
    Row.jump ((Frame.ofMountain p.reduced).height u) ((Frame.ofMountain p.reduced).height v) := by
  have eq : z = a.keyNode := Executable.ref_injective _ (fz.trans a.keyNode_ref.symm)
  subst z
  exact a.raw_parent_jump w.pos w.raw h (edge.rawParent rfl rfl)

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.block_normal
