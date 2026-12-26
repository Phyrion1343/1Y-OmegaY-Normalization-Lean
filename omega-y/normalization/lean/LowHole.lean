import LowAnchor

/-!
Every positive fill lies between an old marker and its effective
image. Its row has the same band, occurs in the new cut column, and
does not occur in the old root column.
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

def Hole (w : Packet p B) (a : Row) (i j : Nat) : Prop :=
  Walk (Frame.ofMountain B) a (p.root.column + w.off) (push p.root.column w.off j) ∧
  (∃ m, Walk (Frame.ofMountain B) a m (p.root.column + w.off)) ∧
  (∀ m, m < p.root.column → ¬ Walk (Frame.ofMountain B) a m (p.root.column + w.off)) ∧
  Bit (Frame.ofMountain p.reduced) (a.coeff 1) p.root.column i j

theorem Valid.hole (h : w.Valid) (ru : Real u) (mem : BucketMem p.marked u.1.val (ref u))
    (hp : (F).P u = some v) (um : w.Maps u z)
    (lo : (F).height u < a) (hi : a ≤ (G).height z) :
    w.Hole a v.1.val u.1.val := by
  obtain ⟨t,rt,ct,ht,first,last⟩ := marked ru mem hp
  have path : Path F (Row.bump ((F).height t) 0) t.1 u.1 := by
    rcases first with eq | pa
    · rw [eq] at last ⊢
      exact .one last
    exact .step pa last
  obtain ⟨r,tm⟩ := w.total rt
  have cr : r.1.val = ξ := by rw [tm.address,ct,w.cut_coord]
  obtain ⟨er,pr⟩ := tm.path um h.root path rfl rfl (adjacent (Cut.l p) rt)
    (by rw [ht]; exact adjacent (Cut.l p) ru)
  have eq := bump_zero_inj er
  have lo' := ht.trans_lt lo
  have hi' := hi.trans_eq eq.symm
  have rs : Short (Row.bump ((G).height r) 0) := path_short w.normal h.target pr
  have fs := path_short (Cut.l p) h.source path
  have er' : (Row.bump ((G).height r) 0).coeff 1 =
      (Row.bump ((F).height t) 0).coeff 1 := h.up tm
  obtain ⟨sa,ka⟩ := h.between tm lo' hi'
  have band : a.coeff 1 = (Row.bump ((F).height t) 0).coeff 1 := by
    rw [Row.coeff_bump_high (show 0 < 1 by decide),ka]
  have l := hi'.trans_lt (Row.lt_bump _ 0)
  have ol := (one_le_height (Cut.l p).toOrdered rt).trans_lt lo'
  have occ := smaller_occurs w.normal (pr.ready w.normal).1 ol.le
    (sa.band rs (band.trans er'.symm)) l
  obtain ⟨x,g⟩ := father w.normal occ ol
  refine ⟨⟨r.1,z.1,cr,um.address,pr.descend w.normal (occ.to_ready w.normal ol) l⟩,
    ⟨_,_,_,rfl,cr,.one g⟩,?_,?_⟩
  · intro m lm walk
    obtain ⟨i,j,_,cj,f⟩ := (h.anchor lm).mp walk
    exact tm.exclude ct rt lo' hi' (by rw [Fin.ext (ct.trans cj.symm)]; exact f.occurs (Cut.l p))
  · have port : Port F (Row.bump ((F).height t) 0) t.1 :=
      ⟨(path.ready (Cut.l p)).1,tm.exclude ct rt (Row.lt_bump _ _)
        ((succ_le_row lo').trans hi')⟩
    exact ⟨_,_,_,_,ct,rfl,rfl,fs,band.symm,port,first.imp_left (congrArg Sigma.fst),.one last⟩

theorem Valid.filled (h : w.Valid) {e : RealStoredEdge (Frame.ofMountain B)}
    (f : w.Filled j e) :
    ∃ i, e.parent.1.val = μ i ∧ w.Hole ((G).height e.upper) i j := by
  obtain ⟨u,v,z,ru,cu,mem,hp,eq,um,lo,hi⟩ := f.real
  exact ⟨_,eq,cu ▸ h.hole ru mem hp um lo hi⟩

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Valid.filled
