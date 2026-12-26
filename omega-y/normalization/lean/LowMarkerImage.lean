import LowOrigin

/-!
A positive gap identifies the real original marker, the control
edge at the top of the gap, and the shared horizontal coordinate of
the parents. In particular the phantom cannot cause an extra row.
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

variable {j : Nat} {e : RealStoredEdge (Frame.ofMountain B)}

theorem maps_with (w : Packet p B) {b : Nat} {s : Mountain} {refs : List Ref}
    (b' : b = w.k+1) (s' : s = w.start) (r' : refs = w.refs)
    (lt : p.root.column < u.1.val)
    (c : EffectiveCopyOccurrence p b s refs u B) (h : ref z = c.outputRef) : w.Maps u z := by
  subst b s refs
  exact .copied lt c h

theorem marker_image (packet : CopiedNodeOrigin p B r)
    (b : packet.block = w.k+1) (s : packet.start = w.start) (rr : packet.references = w.refs)
    {m : Ref} (hm : m ∈ packet.data.bucket) (col : z.1 = r.1)
    (hz : (G).height z = (packet.data.marker_data m hm).targetCell.row)
    (g : (packet.data.marker_data m hm).current.row < (G).height z) :
    ∃ u, Real u ∧ u.1.val = packet.sourceColumn ∧ BucketMem p.marked u.1.val (ref u) ∧
      w.Maps u z ∧ (F).height u = (packet.data.marker_data m hm).current.row := by
  let md := packet.data.marker_data m hm
  let x : Fin (F).width := ⟨packet.sourceColumn, packet.source_bound⟩
  have len : (F).length x = packet.data.sources.size :=
    congrArg Array.size (Array.getElem?_eq_some_iff.mp packet.source_read).2
  let u : (F).Node := ⟨x, ⟨m.index, by
    rw [len]
    exact (Array.getElem?_eq_some_iff.mp md.current_at).1⟩⟩
  have atU : cellAt p.reduced (ref u) = .ok md.current :=
    cellAt_ok_iff.mpr ⟨_,packet.source_read,md.current_at⟩
  have hu : (F).cell u = md.current := Except.ok.inj
    ((cellAt_of_frame_node _ _).symm.trans atU)
  have real : Real u := by
    change 0 < m.index
    by_contra! bad
    have zero : md.current.row = 0 := by
      have c : packet.data.sources[0]? = some md.current :=
        (congrArg (fun i : Nat => packet.data.sources[i]?) (show 0 = m.index by omega)).trans md.current_at
      rw [Option.some.inj (c.symm.trans packet.data.source_valid.phantom)]
      rfl
    rw [hz,packet.data.target_zero hm zero,zero] at g
    exact lt_irrefl _ g
  have mem : BucketMem p.marked u.1.val (ref u) := by
    have id : ref u = m := congrArg₂ Ref.mk (packet.data.marker_columns m hm).symm rfl
    rw [id]
    exact hm
  have read := packet.read_same_column z col
  let copy : EffectiveCopyOccurrence p packet.block packet.start packet.references u B := {
    before := packet.before, column := packet.column, state := packet.state, data := packet.data,
    read := {
      source_at := by rw [hu]; exact md.current_at
      copy_run := packet.copy_run
      marker := m
      marker_mem := hm
      marker_before := le_rfl
      no_between := by intro i l k; exact False.elim (l.not_ge (show i ≤ m.index from k))
      source_lower := by rw [hu]
      outputIndex := z.2.val
      outputCell := (G).cell z
      output_at := read
      output_row := by rw [hu,Row.lift_at_root]; exact hz }
    preserved := packet.preserved }
  exact ⟨u,real,rfl,mem,w.maps_with b s rr packet.source_right copy
    (congrArg₂ Ref.mk ((congrArg Fin.val col).trans packet.target_column.symm) rfl),
    congrArg Cell.row hu⟩


theorem Filled.real (h : w.Filled j e) :
    ∃ u v z, Real u ∧ u.1.val = j ∧ BucketMem p.marked u.1.val (ref u) ∧
      (F).P u = some v ∧ e.parent.1.val = push p.root.column w.off v.1.val ∧
      w.Maps u z ∧ (F).height u < (G).height e.upper ∧ (G).height e.upper ≤ (G).height z := by
  obtain ⟨d,jc,b,s,rr,m,hm,gap,o,hf,ho,hs⟩ := h
  obtain ⟨control,col,pc,_,hc,_,_⟩ := d.reference_gap_control_edge w.pos hm hf ho
  obtain ⟨r,y,pr,cell,c,l,lt,le,step⟩ := fill_rows e d hm hf ho hs
  obtain ⟨g,k⟩ := Row.fillLadder_bounds lt step
  have lo := l.trans_lt g
  have hi : (G).height e.upper ≤ (G).height control.lower := by
    rw [hc,← congrArg Cell.row cell]
    exact k.trans le
  obtain ⟨u,ru,cu,mem,um,hu⟩ := marker_image d b s rr hm col hc (lo.trans_le hi)
  obtain ⟨v,hp,_,_⟩ := p.real_marker_parent ru mem
  obtain ⟨t,vm,ht,_⟩ := um.edge (cu.trans_gt d.source_right) hp
  have eq : t = r := by
    rw [← w.normal.rawParent_eq_P control.lower_real,control.parent_eq] at ht
    exact (Option.some.inj ht.symm).trans (Executable.ref_injective _ (pc.trans pr.symm))
  exact ⟨u,v,_,ru,cu.trans jc,mem,hp,by rw [c,← eq,vm.address],um,hu.trans_lt lo,hi⟩

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Filled.real
