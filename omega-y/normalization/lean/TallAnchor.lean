import OmegaTranslate

/-!
A one-way boundary invariant in all dimensions, without any
restriction on the input heights. This also works for the first
event at or above ω².
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}

def FromRoot (p : Preparation front last) (pos : 1 < last) (k : Nat) : Prop :=
  ∀ {a i}, i < p.root.column →
    Walk (Frame.ofMountain p.reduced) a i p.root.column →
    Walk (Frame.ofMountain (p.physicalBlock pos k)) a i (Splice.blockWidth front.length p.root.column k)

namespace Packet
variable {w : Packet p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B

theorem paths_of (w : Packet p B) (v : FromRoot p w.pos w.k) : w.RootPaths := by
  intro a i j c t
  have l : i.val < p.root.column := (show i.val < j.val from t.lt (Cut.l p).toOrdered).trans_eq c
  have e := v l (a:=a) ⟨i,j,rfl,c,t⟩
  rw [← w.before] at e
  have n : (Frame.ofMountain w.start).Normal := by rw [w.before]; exact block_normal p w.pos w.k
  have o := p.physicalBlock_size w.pos w.k
  rw [← w.before] at o
  have d := w.boundary
  rw [o,Nat.add_sub_cancel] at d
  rw [← d]
  have same : Shared w.start B w.start.size := fun t h => (w.state.start_preserved t h).symm
  exact (shared_walk n w.normal same (by omega)).mp e

theorem rightward (w : Packet p B) (rp : w.RootPaths) {i j : Nat} {a : Row}
    (l : i < p.root.column) (t : Walk F a i j) : Walk G a i (push p.root.column w.off j) := by
  obtain ⟨x,y,rfl,rfl,g⟩ := t
  obtain ⟨u,rfl,b,d,rfl⟩ := (g.ready (Cut.l p)).1
  have m : w.Maps u (w.preserved.mapNode u) := .fixed l (w.preserved.mapNode_ref u)
  obtain ⟨v,r,im,c,_,_,t⟩ := m.relay rp b g
  rw [w.preserved.mapNode_height] at t
  exact ⟨_,_,w.preserved.mapNode_column u,by rw [im.address,c],t⟩

end Packet

theorem from_root (p : Preparation front last) (pos : 1 < last) (k : Nat) :
    FromRoot p pos k := by
  have eq : ∀ {a i}, i < p.root.column →
      (Walk (Frame.ofMountain p.reduced) a i front.length ↔
       Walk (Frame.ofMountain p.reduced) a i p.root.column) := by
    intro a i l
    obtain ⟨g⟩ := p.root_geometry pos
    exact (Cut.walks_left pos g l).trans
      (shared_walk (Cut.n p) (Cut.l p) (Cut.share p) p.root_before_last)
  induction k with
  | zero =>
    intro a i l t
    rw [p.physicalBlock_zero]
    simpa only [Splice.blockWidth,zero_mul,add_zero] using (eq l).mpr t
  | succ k ih =>
    obtain ⟨w,cw⟩ := Packet.exists_run p pos k
    intro a i l t
    have e := w.rightward (w.paths_of (by rw [cw]; exact ih)) l ((eq l).mpr t)
    rw [push,if_neg (not_lt_of_ge p.root_before_last.le),w.off_eq,cw] at e
    exact e

theorem Packet.paths (w : Packet p B) : w.RootPaths := w.paths_of (from_root p w.pos w.k)

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.paths
