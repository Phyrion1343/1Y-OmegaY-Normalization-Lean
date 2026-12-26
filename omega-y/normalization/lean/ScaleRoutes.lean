import ScaleForwardMark

/-!
Bottom paths, edges and static rows inside a moved segment.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w L : Nat}
  {K J H P k l : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
namespace Slide
variable (h : Slide A B a L n)
include h
local notation "μ" => push a L

theorem at_image (u : j < n) (v : B k (μ i) (μ j)) :
    ∃ g, A g i j ∧ k ≤ g.map (μ) :=
  (h.back u (push_less.mp (lt v)) (Group.last h.strict i) v).2

theorem path (u : j < n) : Touch B (μ i) (μ j) ↔ Touch A i j := by
  constructor
  · rintro ⟨_,v⟩
    obtain ⟨_,r,_⟩ := h.at_image u v
    exact touch r
  rintro ⟨_,b⟩;exact touch (h.carry u b)

theorem path' (u : j < n) : Contains B (μ i) (μ j) ↔ Contains A i j := by
  unfold Contains;rw [h.strict.injective.eq_iff,h.path u]

theorem child (l : a ≤ i) (u : j < n) : Child B (μ i) (μ j) ↔ Child A i j := by
  constructor
  · intro v
    exact ⟨(h.path u).mp v.path,fun t e => v.last (push_strict _ _ t) ((h.path u).mpr e)⟩
  intro v
  refine ⟨(h.path u).mpr v.path,?_⟩
  intro t z c
  obtain ⟨b,rfl⟩ := push_onto L l (Nat.le_of_lt z)
  exact v.last (push_less.mp z) ((h.path u).mp c)

theorem edge (u : j < n) : Edge B (μ i) (μ j) (K.map (μ)) ↔ Edge A i j K := by
  constructor
  · intro v
    exact ⟨h.reflect u v.bit,fun ⦃_⦄ b =>
      (shiftMono _ _).le_iff_le.mp (v.high (h.carry u b))⟩
  intro v
  refine ⟨h.carry u v.bit,?_⟩
  intro k b
  obtain ⟨g,p,d⟩ := h.at_image u b
  exact d.trans ((shiftMono _ _).monotone (v.high p))

theorem tall (l : a ≤ i) (u : j < n) :
    TallAt B (μ i) (K.map (μ)) (μ j) ↔ TallAt A i K j := by
  constructor
  · rintro ⟨b,k,v,e,t⟩
    obtain ⟨b,rfl⟩ := push_onto L l (Nat.le_of_lt (lt v))
    have w := (h.path' u).mp t
    obtain ⟨g,z,y⟩ := h.at_image (w.le.trans_lt u) v
    exact ⟨_,_,z,(shiftMono _ _).lt_iff_lt.mp (e.trans_le y),w⟩
  rintro ⟨_,_,v,e,t⟩
  exact ⟨_,_,h.carry (t.le.trans_lt u) v,shiftMono _ _ e,(h.path' u).mpr t⟩

theorem static (l : a ≤ i) (u : i < n) (o : Ordered B) (s : Same B A (a+1))
    (c : Contains A a i) (vK : K.Valid) (e : K ≠ .sky) : Static B (μ i) (K.map (μ)) ↔ Static A i K := by
  unfold Static
  rw [Addr.deg_map,Addr.q_map e]
  apply forall_congr'
  intro _
  apply not_congr
  rcases Nat.lt_or_ge K.q a with t|t
  · constructor
    · intro v
      rw [push_left t,map_left vK ((Addr.size_eq e).trans_le t)] at v
      exact ((v.earlier o t (by rw [push_right l];omega : a ≤ μ i)).same s.symm
        (Nat.lt_succ_self _)).trans c
    rintro ⟨b,g,v,q,w⟩
    exact ⟨_,_,h.carry (w.le.trans_lt u) v,shiftMono _ _ q,(h.path' u).mpr w⟩
  exact h.tall t u
end Slide

end Table

end OmegaY.Normalization.Scale
