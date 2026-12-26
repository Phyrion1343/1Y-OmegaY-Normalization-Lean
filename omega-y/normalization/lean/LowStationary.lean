import LowReflect

/-!
Paths reaching a frozen column keep their actual physical height.
The inverse uses uniqueness of a port in a fixed band. Thus equality
of the named tables also advances the boundary invariant.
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
variable {j i q m k : Nat} {a b : Row}
local notation "y₀" => p.root.column
local notation "μ" => push p.root.column w.off
local notation "ξ" => p.root.column + w.off
open OneY.Normalization (pull pull_push push_strict)
local notation "π₀" => pull p.root.column w.off
variable {e : RealStoredEdge (Frame.ofMountain B)}

theorem Valid.fixed_port (h : w.Valid) {x : Fin (F).width}
    (s : Port F a x) (l : x.val < p.root.column) :
    ∃ y, y.val = x.val ∧ Port G a y := by
  obtain ⟨⟨u,rfl,b,d,rfl⟩,e⟩ := s
  have f : w.Maps u (w.preserved.mapNode u) := .fixed l (w.preserved.mapNode_ref u)
  have r := h.port f b ⟨⟨u,rfl,b,d,rfl⟩,e⟩
  rw [w.preserved.mapNode_height] at r
  exact ⟨_,w.preserved.mapNode_column _,r⟩

theorem Valid.stationary (h : w.Valid) (l : i < p.root.column) :
    Walk G a i (μ j) ↔ Walk F a i j := by
  have rwc : μ i = i := if_pos l
  constructor
  · rintro ⟨x,y,rfl,c,g⟩
    obtain ⟨q,t⟩ := trace_of_path w.normal g
    have sq := path_short w.normal h.target g
    have low := (show q.val ≤ x.val from t.le w.normal).trans_lt l
    have b := t.bit sq
    rw [c] at b
    have b' := (h.back b (.inr l)).1
    rw [pull,if_pos low,pull,if_pos l] at b'
    obtain ⟨r,u,v,s,cr,cu,cv,ss,d,f⟩ := b'
    obtain ⟨z,cz,pz⟩ := h.fixed_port f.port (cr.trans_lt low)
    rw [Fin.ext (cz.trans cr)] at pz
    obtain rfl := pz.unique t.port w.normal (ss.band sq d)
    exact ⟨u,v,cu,cv,f.right⟩
  rintro ⟨x,y,rfl,rfl,g⟩
  obtain ⟨q,t⟩ := trace_of_path (Cut.l p) g
  have sq := path_short (Cut.l p) h.source g
  have low := (show q.val ≤ x.val from t.le (Cut.l p)).trans_lt l
  obtain ⟨z,cz,pz⟩ := h.fixed_port t.port low
  obtain ⟨r,u,v,s,cr,cu,cv,ss,d,f⟩ := h.forward (t.bit sq)
  rw [push,if_pos low] at cr
  rw [Fin.ext (cz.trans cr.symm)] at pz
  obtain rfl := f.port.unique pz w.normal (ss.band sq d)
  exact ⟨u,v,cu.trans rwc,cv,f.right⟩


end Packet

def AtCut (p : Preparation front last) (pos : 1 < last) (k : Nat) : Prop :=
  ∀ {a i}, i < p.root.column →
    (Walk (Frame.ofMountain (p.physicalBlock pos k)) a i (Splice.blockWidth front.length p.root.column k) ↔
     Walk (Frame.ofMountain p.reduced) a i p.root.column)

theorem Packet.valid_of (w : Packet p B) (s : MountainKeyDimension p.initial 1)
    (v : AtCut p w.pos w.k) : w.Valid := by
  refine ⟨s,?_⟩
  intro a i l
  have e := v l (a := a)
  rw [← w.before] at e
  have n : (Frame.ofMountain w.start).Normal := by rw [w.before]; exact block_normal p w.pos w.k
  have o := p.physicalBlock_size w.pos w.k
  rw [← w.before] at o
  have d := w.boundary
  rw [o,Nat.add_sub_cancel] at d
  rw [← d]
  have same : Shared w.start B w.start.size := fun t h => (w.state.start_preserved t h).symm
  exact (shared_walk n w.normal same (by omega)).symm.trans e

theorem at_cut (p : Preparation front last) (pos : 1 < last)
    (s : MountainKeyDimension p.initial 1) (k : Nat) : AtCut p pos k := by
  have eq : ∀ {a i}, i < p.root.column →
      (Walk (Frame.ofMountain p.reduced) a i front.length ↔
       Walk (Frame.ofMountain p.reduced) a i p.root.column) := by
    intro a i l
    obtain ⟨g⟩ := p.root_geometry pos
    exact (Cut.walks_left pos g l).trans
      (shared_walk (Cut.n p) (Cut.l p) (Cut.share p) p.root_before_last)
  induction k with
  | zero =>
    intro a i l
    rw [p.physicalBlock_zero]
    simpa only [Splice.blockWidth,zero_mul,add_zero] using eq l (a:=a)
  | succ k ih =>
    obtain ⟨w,cw⟩ := Packet.exists_run p pos k
    have v := w.valid_of s (by rw [cw]; exact ih)
    intro a i l
    have e := v.stationary l (a:=a) (j:=front.length)
    rw [push,if_neg (not_lt_of_ge p.root_before_last.le),w.off_eq,cw] at e
    exact e.trans (eq l)

theorem Packet.valid (w : Packet p B) (s : MountainKeyDimension p.initial 1) : w.Valid :=
  w.valid_of s (at_cut p w.pos s w.k)

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.valid
#print axioms OmegaY.Normalization.Low.at_cut
