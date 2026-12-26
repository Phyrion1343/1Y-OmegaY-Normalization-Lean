import LowHole

/-!
Preservation of named paths, including their first column. A missing
successor between two old heights remains missing at the corresponding
new height. The jump at a boundary may be subdivided.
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

theorem Valid.port (h : w.Valid) (um : w.Maps u z) {d : Nat}
    (bu : Below F (Row.bump ((F).height u) d) u)
    (po : Port F (Row.bump ((F).height u) d) u.1) :
    Port G (Row.bump ((G).height z) d) z.1 := by
  have bz := um.below h.root bu
  refine ⟨⟨z,rfl,bz,d,rfl⟩,?_⟩
  intro occ
  obtain ⟨_,l,t,_,c,f,row⟩ := father w.normal occ
    ((one_le_height w.normal.toOrdered bz.real).trans_lt bz.lt)
  obtain rfl := bz.unique (parent_below w.normal f row).1 w.normal.toOrdered c
  obtain ⟨r,e⟩ := w.normal.upper_of_parent f
  cases he : (F).upper u with
  | none =>
    rw [um.terminal bu.real he] at e
    contradiction
  | some v =>
    obtain ⟨p0,hp,eq,_⟩ := (Cut.l p).upper_step _ _ bu.real he
    obtain ⟨s,es,hs⟩ := um.above h.root hp
    obtain rfl := Option.some.inj (es.symm.trans e)
    have de := (Row.bump_strictMono_exponent ((G).height z)).injective
      (hs.symm.trans ((aboveHeight_of_upper es).symm.trans row))
    exact po.2 ⟨v,(upper_spec he).1,by
      change 0 < v.2.val
      rw [(upper_spec he).2]
      omega,by rw [eq,Row.B,de]⟩

theorem Valid.carry (h : w.Valid) (um : w.Maps u z)
    {x y : Fin (F).width} {d : Nat}
    (bu : Below F (Row.bump ((F).height u) d) u)
    (t : Trace F (Row.bump ((F).height u) d) x y u.1) :
    ∃ m n : Fin (G).width, m.val = μ x.val ∧ n.val = μ y.val ∧
      Trace G (Row.bump ((G).height z) d) m n z.1 := by
  have fn := Cut.l p
  obtain ⟨b,cb,bb,_⟩ := t.port.1
  obtain ⟨v,cv,bv,_⟩ := (t.right.ready fn).1
  obtain ⟨s,bm⟩ := w.total bb.real
  obtain ⟨r,vm⟩ := w.total bv.real
  obtain ⟨e,y'⟩ := vm.path um h.root t.right cv rfl bv bu
  obtain ⟨e',_⟩ := bm.path um h.root t.full cb rfl bb bu
  have eq := t.port.1.eq_bump fn.toOrdered cb bb
  have pb := h.port bm (d := d) (by rw [eq]; exact bb)
    (by rw [eq,cb]; exact t.port)
  refine ⟨s.1,r.1,by rw [bm.address,cb],by rw [vm.address,cv],e' ▸ pb,?_,e ▸ y'⟩
  rcases t.left with l|l
  · exact .inl (Fin.ext (by rw [bm.address,vm.address,cb,cv,l]))
  exact .inr (e' ▸ (bm.path vm h.root l cb cv bb bv).2)

theorem Valid.forward (h : w.Valid) (f : Bit F k q i j) :
    Bit G k (μ q) (μ i) (μ j) := by
  obtain ⟨x,y,j,a,rfl,rfl,rfl,_,rfl,t⟩ := f
  have n := Cut.l p
  obtain ⟨u,cu,bu,d,rfl⟩ := (t.right.ready n).2
  subst j
  obtain ⟨z,um⟩ := w.total bu.real
  obtain ⟨m,n,c,e,v⟩ := h.carry um bu t
  exact ⟨m,n,z.1,_,c,e,um.address,path_short w.normal h.target v.right,h.up um,v⟩

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Valid.forward
