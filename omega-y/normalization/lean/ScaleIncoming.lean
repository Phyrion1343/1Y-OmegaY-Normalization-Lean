import ScaleTransport

/-!
Reflection of an arbitrary path via its last leg. A filled leg is
bounded by the transported upper endpoint of its originating edge.
There is no need to put a separate bound on the number of fill rows.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
theorem incoming {F : Frame} (n : F.Normal) {h : Addr} {i j : ℕ}
    (s : Marked F h i j) :
    ∃ e : RealStoredEdge F, e.lower.1.val = j ∧ i ≤ e.parent.1.val ∧
      At F j (F.height e.upper) h := by
  obtain ⟨x,y,a,rfl,rfl,d,t⟩ := s
  obtain ⟨_,_,b,_⟩ := d.ready n
  have high := (one_le_height n.toOrdered b.real).trans_lt b.lt
  obtain ⟨q,u,v,rfl,rfl,hp,ha⟩ := father n (t.occurs n) high
  have g : Leg F a v.1 u.1 := ⟨_,_,rfl,rfl,hp,ha⟩
  obtain ⟨z,f⟩ := n.upper_of_parent hp
  have ru := (parent_below n hp ha).1.real
  refine ⟨⟨u,z,v,ru,f,(n.rawParent_eq_P ru).trans hp⟩,rfl,last_left n g t,?_⟩
  change At F u.1.val (F.height z) h
  rw [← aboveHeight_of_upper f,ha]
  exact ⟨_,rfl,.inr (d.travel t)⟩

namespace Motion
variable {w : Packet p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}
  {j i q m k : Nat} {a b : Row} {g h : Addr}
local notation "y₀" => p.root.column
local notation "μ" => push p.root.column w.off
local notation "ξ" => p.root.column + w.off
local notation "X" => ofBuild p.reduced_build
local notation "Y" => out w

variable {e : RealStoredEdge (Frame.ofMountain B)}

theorem parent_of (m : w.Maps u z) (s : (F).P u = some v)
    (t : At G z.1.val a g) (c : i ≤ μ v.1.val)
    (l : a ≤ Row.bump ((G).height z) (Row.jump ((F).height u) ((F).height v))) :
    (X).Predecessor (μ) u.1.val i g := by
  have n := Cut.l p
  let b := Row.bump ((F).height u) (Row.jump ((F).height u) ((F).height v))
  have eq : (F).aboveHeight u = b := n.above_row s
  have e : Path F b v.1 u.1 := .one ⟨_,_,rfl,rfl,s,eq⟩
  obtain ⟨h,x⟩ := event_exists n (e.ready n).1
  have y := solid (x.travel e) rfl (parent_below n s eq).1 m
  rw [x.degree (show b = Row.bump ((F).height u) _ from rfl)] at y
  have v' : At G z.1.val _ (h.map (μ)) := ⟨_,rfl,.inr y⟩
  exact ⟨_,c,h,⟨_,_,_,rfl,rfl,x,e⟩,
    le_of_not_gt fun b => l.not_gt ((v'.lt w.normal (normal w) t).mpr b)⟩

theorem parent (w : Packet p B) (l : p.root.column < j)
    (v : (out w) g i (push p.root.column w.off j)) :
    (X).Predecessor (push p.root.column w.off) j i g := by
  obtain ⟨e,c,r,t⟩ := incoming w.normal v
  have b : e.lower.1.val < B.size := e.lower.1.isLt
  rw [w.size] at b
  have e' : e.lower.1.val = j + w.off := c.trans (push_right l.le)
  rcases w.classify e l (by omega) e' with ⟨u,v,cu,hp,um⟩|e0
  · obtain ⟨z,vm,he,_⟩ := um.edge (l.trans_eq cu.symm) hp
    rw [← w.normal.rawParent_eq_P e.lower_real,e.parent_eq] at he
    obtain rfl := Option.some.inj he
    have d := r.trans_eq vm.address
    obtain ⟨z,up,f⟩ := um.above w.paths hp
    have eZ := Option.some.inj (up.symm.trans e.upper_eq)
    subst z
    rw [← c] at t
    exact cu ▸ parent_of um hp t d f.le
  obtain ⟨u,v,z,_,cu,_,hp,eq,um,_,y⟩ := e0.real
  rw [← cu,← um.address] at t
  exact cu ▸ parent_of um hp t (r.trans_eq eq) (y.trans (Row.lt_bump _ _).le)

end Motion

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Motion.parent
