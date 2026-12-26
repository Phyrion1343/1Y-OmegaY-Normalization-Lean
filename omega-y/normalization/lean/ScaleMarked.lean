import ScaleZero

/-!
A live descendant cannot get stuck at an old zero degree. This also rules out strengths in the open gap between a marked parent and its child.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem TallAt.lower_key (h : TallAt A i J t) (e : K ≤ J) :
    TallAt A i K t := by
  obtain ⟨_,_,b,v,z⟩ := h
  exact ⟨_,_,b,e.trans_lt v,z⟩

theorem Child.near (h : Child A d i) (o : Ordered A) (l : d < q) (z : q < i)
    (b : Touch A q t) (w : i ≤ t) : False :=
  h.last l (o.interval b z w)

theorem Child.no_root (h : Child A d i) (o : Ordered A) (b : A k j t)
    (w : i ≤ t) : k.q ≤ d ∨ i ≤ k.q := by
  by_cases v : d < k.q ∧ k.q < i
  · exact False.elim (h.near o v.1 v.2 (touch (root b)) w)
  omega

theorem Faces.direct (h : Faces A d i) (v : Touch A i t) (e : Live A t)
    (b : A k d t) : A k i t :=
  Classical.byContradiction fun g => (h v b g).1.leaf (.inr v) e

theorem Mark.zero (h : Mark A d i J) (b : A (P.tip d 0) d i) :
    Loc A i (P.tip i 0) := (loc b).raise_zero h.same

theorem Mark.level (h : Mark A d i J) (b : A (P.tip d 0) d i) :
    P.tip i 0 < J ∨ J = P.tip d 0 := by
  rcases (h.label.high b).eq_or_lt with e|e
  · exact .inr e.symm
  exact .inl (h.proper.after_zero (valid h.label.bit) (pos h.label.bit) h.label.le
    (valid b) h.parent.path.lt.le e)

theorem Mark.at_renew (h : Mark A d i J) (b : A (P.tip d 0) d i) :
    P.tip i 0 ≤ renew d i J := by
  rw [renew_map (valid h.label.bit) h.label.le h.parent.path.lt.le]
  have v := (shiftMono d (i-d)).monotone (h.label.high b)
  rwa [Addr.map_tip,map_left (valid b).1 (valid b).2.1,push_at,Nat.add_sub_of_le h.parent.path.lt.le] at v

theorem Starts.tall (h : Starts A d i J) (o : Ordered A) (z : Touch A i t)
    (v : Live A t) : TallAt A i (renew d i J) t := by
  obtain ⟨b,c,w⟩ := z.child
  have e : Live A b := by
    rcases w with rfl|w
    · exact v
    exact w.live o
  exact (h c e).trans w

theorem Mark.no_stay (h : Mark A d i J) (o : Ordered A)
    (w : Touch A i t) (v : Live A t) (b : A (P.tip d 0) d i)
    (u : A (P.tip d 0) i t) : A (P.tip i 0) i t := by
  obtain ⟨k,e⟩ := w.edge
  apply lower e.bit (h.zero b)
  by_contra! j
  have s := (h.grows.tall o w v).lower_key (h.at_renew b)
  exact ((h.old b le_rfl w e (e.high u) j).2.2
    (s.lower_key (Addr.tip_left _ h.parent.path.lt _ _).le)).1 v

theorem Mark.request (h : Mark A d i J) (o : Ordered A)
    (w : Touch A i t) (v : Live A t) (b : A (P.tip d 0) d t) :
    A (P.tip i 0) i t := by
  have t' := h.face.direct w v b
  exact h.no_stay o w v (source t' h.parent.path.lt) t'

theorem Mark.available (h : Mark A d i J) (o : Ordered A)
    (w : Contains A i j) (v : Live A j) (b : A (P.tip d 0) j t) :
    Loc A j (P.tip i 0) := by
  rcases w with rfl|w
  · exact h.zero (source b h.parent.path.lt)
  exact Loc.of_bit (h.request o w v (source b (h.parent.path.lt.trans w.lt)))

theorem Mark.stuck (h : Mark A d i J) (o : Ordered A) (l : i ≤ j)
    (b : A (P.tip d 0) j t) (w : Touch A i t) (u : ¬A (P.tip i 0) j t) :
    Edge A j t (P.tip d 0) := by
  have v := h.available o ((show Contains A i t from .inr w).earlier (.inr (touch b)) l)
    ((touch b).live o) b
  obtain ⟨K,z⟩ := (touch b).edge
  have q := h.parent.height o w.lt.le (root b)
  rwa [← (h.old q l w z (z.high b)
    (lt_of_not_ge fun g => u (lower z.bit v g))).1]

theorem Mark.tight (h : Mark A d i J) (o : Ordered A)
    (w : Touch A i j) (u : A k d j) : k ≤ J :=
  h.label.high (h.parent.height o w.lt.le u)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Mark.stuck
