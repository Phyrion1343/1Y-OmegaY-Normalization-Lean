import LowCarry

/-!
Read the last leg of any ancestor trace. When its lower endpoint
is an effective occurrence, the descriptor is the image of an old
descriptor, with exactly the translated immediate parent.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}

theorem incoming {F : Frame} (n : F.Normal) {q i j k : Nat} (h : Bit F k q i j) :
    ∃ e : RealStoredEdge F, e.lower.1.val = j ∧ i ≤ e.parent.1.val ∧
      Bit F k q e.parent.1.val j ∧
      ∃ b : Fin F.width, b.val = q ∧ (F.height e.upper).coeff 1 = k ∧
        Trace F (F.height e.upper) b e.parent.1 e.lower.1 := by
  obtain ⟨q,i,j,a,rfl,rfl,rfl,s,rfl,t⟩ := h
  obtain ⟨x,⟨u,p0,c,r,hp,ha⟩⟩ := father n (t.right.occurs n) (t.port.above n)
  subst x j
  have g : Leg F a p0.1 u.1 := ⟨_,_,rfl,rfl,hp,ha⟩
  have l := last_left n g t.right
  have le : q ≤ p0.1 := (t.le n).trans l
  have v : Trace F a q p0.1 u.1 := ⟨t.port,le.eq_or_lt.imp_right
    (fun f => t.full.suffix (.one g) n f),.one g⟩
  obtain ⟨z,f⟩ := n.upper_of_parent hp
  have ru := (parent_below n hp ha).1.real
  refine ⟨⟨u,z,p0,ru,f,(n.rawParent_eq_P ru).trans hp⟩,rfl,l,v.bit s,q,rfl,?_⟩
  change (F.height z).coeff 1 = a.coeff 1 ∧ Trace F (F.height z) q p0.1 u.1
  rw [← aboveHeight_of_upper f,ha]
  exact ⟨rfl,v⟩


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

theorem Valid.regular (h : w.Valid) {x : Fin (G).width}
    (t : Trace G ((G).height e.upper) x e.parent.1 e.lower.1)
    (r : p.root.column < u.1.val) (hp : (F).P u = some v)
    (um : w.Maps u e.lower) :
    e.parent.1.val = μ v.1.val ∧
    Bit F (((G).height e.upper).coeff 1) (π₀ x.val) v.1.val u.1.val ∧
    ¬ (p.root.column ≤ x.val ∧ x.val < ξ) := by
  have fn := Cut.l p
  obtain ⟨z,vm,he,jump⟩ := um.edge r hp
  rw [← w.normal.rawParent_eq_P e.lower_real,e.parent_eq] at he
  obtain rfl := Option.some.inj he
  let d := Row.jump ((F).height u) ((F).height v)
  have a : (F).aboveHeight u = Row.bump ((F).height u) d := fn.above_row hp
  have b : (G).height e.upper = Row.bump ((G).height e.lower) d := by
    rw [← aboveHeight_of_upper e.upper_eq,w.normal.above_row
      ((w.normal.rawParent_eq_P e.lower_real).symm.trans e.parent_eq),Row.B,jump]
  obtain ⟨q,old⟩ := trace_of_path fn (Path.one (show Leg F _ v.1 u.1 from ⟨_,_,rfl,rfl,hp,a⟩))
  obtain ⟨m,l,cm,_,y⟩ := h.carry um (parent_below fn hp a).1 old
  have eq := (congrArg Fin.val (t.unique y w.normal b)).trans cm
  refine ⟨vm.address,?_,?_⟩
  · rw [eq,pull_push,b,h.up um]
    exact old.bit (path_short fn h.source old.right)
  · rw [eq]
    unfold push
    split <;> omega


theorem Valid.across (h : w.Valid) {x y u : Fin (G).width}
    (t : Trace G a x y u) (cj : u.val = μ j) (hole : w.Hole a m j) :
    p.root.column ≤ x.val ∧ x.val < ξ ∧
    Bit G (a.coeff 1) x.val x.val (ξ) ∧
    Bit F (a.coeff 1) (π₀ x.val) m j := by
  obtain ⟨⟨z,u',cz,cu,g⟩,⟨i,l⟩,n,f⟩ := hole
  obtain rfl := Fin.ext (cu.trans cj.symm)
  have nx := (t.start w.normal).2
  have lt : x < z := by
    rcases lt_trichotomy x z with lt|eq|gt
    · exact lt
    · exact False.elim (nx i (by rw [eq,cz]; exact l))
    exact False.elim (t.port.2 ((g.suffix t.full w.normal gt).occurs w.normal))
  have path := t.full.suffix g w.normal lt
  have low : p.root.column ≤ x.val := by
    by_contra! k
    exact n _ k ⟨_,_,rfl,cz,path⟩
  have up : x.val < ξ := (show x.val < z.val from lt).trans_eq cz
  have eq : π₀ x.val = p.root.column := by
    rw [pull,if_neg (not_lt_of_ge low)]
    omega
  exact ⟨low,up,⟨_,_,_,_,rfl,rfl,cz,path_short w.normal h.target path,rfl,
    t.port,.inl rfl,path⟩,by rw [eq]; exact f⟩


theorem Valid.parent (h : w.Valid) (l : p.root.column < j) (f : Bit G k q i (μ j)) :
    ∃ m, i ≤ μ m ∧ Bit G k q (μ m) (μ j) ∧ Bit F k (π₀ q) m j ∧
      (p.root.column ≤ q → q < ξ → Bit G k q q (ξ)) := by
  obtain ⟨e,c,r,g,x,rfl,rfl,t⟩ := incoming w.normal f
  have b : e.lower.1.val < B.size := e.lower.1.isLt
  rw [w.size] at b
  have e' : e.lower.1.val = j + w.off := c.trans (if_neg (not_lt_of_ge l.le))
  rcases w.classify e l (by omega) e' with ⟨u,v,cu,hp,um⟩|e0
  · obtain ⟨eq,v',n⟩ := h.regular t (cu.trans_gt l) hp um
    exact ⟨_,r.trans_eq eq,eq ▸ g,cu ▸ v',fun a b => (n ⟨a,b⟩).elim⟩
  obtain ⟨m,eq,hole⟩ := h.filled e0
  obtain ⟨_,_,v',g'⟩ := h.across t c hole
  exact ⟨_,r.trans_eq eq,eq ▸ g,g',fun _ _ => v'⟩

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Valid.parent
