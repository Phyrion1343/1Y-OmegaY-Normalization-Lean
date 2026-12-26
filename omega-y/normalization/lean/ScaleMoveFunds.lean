import ScaleReindex

/-!
Exact interval transfer beyond an independent insertion.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat} {K J H P : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h : Bar}

namespace Ins
variable (v' : Ins A B a x)
include v'
local notation "μ" => push a x
local notation "π" => pull a x

theorem degree_eq (l : a ≤ i) (t : Nat) :
    degree B (μ i) (μ t) = degree A i t := by
  apply Nat.le_antisymm
  · apply degree.map π
    · intro j e c
      obtain ⟨b,rfl⟩ := push_onto x l (Nat.le_of_lt c.path.lt)
      rw [pull_push]
      exact ⟨push_order.mp e,v'.child.mp c⟩
    intro j k u b z g h
    obtain ⟨p,rfl⟩ := push_onto x l (Nat.le_of_lt b.path.lt)
    obtain ⟨q,rfl⟩ := push_onto x l (Nat.le_of_lt g.path.lt)
    rw [pull_push,pull_push] at h;rw [h]
  exact degree.map μ (fun ⦃j⦄ e c => ⟨(pushMono _ _).monotone e,v'.child.mpr c⟩)
    (fun ⦃_ _⦄ _ _ _ _ e => (pushMono _ _).injective e)

theorem clean_base (w : B.Ordered) (l : a ≤ i) (u : i ≤ t) :
    Clean B (μ i) .base (μ t) ↔ Clean A i .base t := by
  rw [push_right l,push_right (Nat.le_trans l u)]
  constructor
  · intro e r d j s g _ b
    exact e (Nat.add_le_add_right s x) (by omega) (fun _ => trivial)
      ((v'.over w (Nat.le_trans l s)).mpr b)
  intro e r d j s g _ b
  have := b.start
  have z : Over A (r-x) d (j-x) := (v'.over w (by omega : a ≤ r-x)).mp
    (by rw [Nat.sub_add_cancel (by omega : x ≤ r),Nat.sub_add_cancel (by omega : x ≤ j)];exact b)
  exact e (by omega) (by omega) (fun _ => trivial) z

theorem clean_bar (w : B.Ordered) (l : a ≤ i) (u : i ≤ t) :
    Clean B (μ i) (h.map μ) (μ t) ↔ Clean A i h t := by
  cases h with
  | base => exact v'.clean_base w l u
  | row K => exact v'.pass w l u

theorem locked_bar (l : a ≤ i) (u : i ≤ t) (q : ∀ j, p₀ (μ j) = o j) :
    Locked B p₀ (μ i) (μ t) ↔ Locked A o i t := by
  constructor
  · intro m
    obtain ⟨K,f,y⟩ := m.highest
    obtain ⟨k,rfl,_⟩ := v'.project_bit f.bit
    refine ⟨v'.child.mp m.child,⟨k,v'.peaks.mp f,?_⟩,?_⟩
    · rw [Addr.q_map (Table.pos (v'.peaks.mp f).bit),q,q] at y;exact y
    intro j u' z
    exact (v'.stops (Nat.le_trans l u)).mp (m.ends (v'.contains.mpr u') (by rw [q,q,z]))
  intro m
  obtain ⟨K,f,y⟩ := m.highest
  refine ⟨v'.child.mpr m.child,⟨_,v'.peaks.mpr f,by rw [Addr.q_map (Table.pos f.bit),q,q];exact y⟩,?_⟩
  intro j u' z
  have e := v'.kept' u'
  have b := m.ends (j:=π j) (v'.contains.mp (by rw [e];exact u')) (by rw [← q,← q i,e,z])
  have r' := (v'.stops (Nat.le_trans l u)).mpr b
  rwa [e] at r'


theorem paid_bar (w : B.Ordered) (l : a ≤ i) (u : i ≤ t) (q : ∀ j, p₀ (μ j) = o j) :
    Paid B p₀ D M L (μ i) (h.map μ) (μ t) ↔ Paid A o D M L i h t := by
  constructor
  · intro p
    exact p.move (Nat.le_of_eq (v'.degree_eq l t).symm)
      (fun _ => (v'.locked_bar l u q).mp) (v'.clean_bar w l u).mp
      (fun _ => Nat.le_of_eq (v'.gauge l D M L))
  intro p
  exact p.move (Nat.le_of_eq (v'.degree_eq l t))
    (fun _ => (v'.locked_bar l u q).mpr) (v'.clean_bar w l u).mpr
    (fun _ => Nat.le_of_eq (v'.gauge l D M L).symm)

theorem funded_iff (w : B.Ordered) (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    Funded B p₀ n M L g (μ i) ↔ Funded A o n M L g i := by
  constructor
  · intro f h t z e
    have p := (v'.span_bar w l q).mpr z
    apply (v'.paid_bar w l (Nat.le_of_lt z.lt) q).mp
    exact f p (by rw [v'.grade_eq w l q];exact e)
  intro f h t z e
  obtain ⟨b,rfl⟩ := v'.at_bar (Bar.allowed_of_valid z.valid)
  obtain ⟨j,rfl⟩ := push_onto x l (Nat.le_of_lt z.lt)
  have p := (v'.span_bar w l q).mp z
  apply (v'.paid_bar w l (Nat.le_of_lt p.lt) q).mpr
  rw [v'.grade_eq w l q] at e
  exact f p e

theorem funded_at (w : B.Ordered) (q : ∀ j, p₀ (μ j) = o j)
    (u : ∀ j, a ≤ j → Funded A o n M L g j)
    (s : a+x ≤ i) : Funded B p₀ n M L g i := by
  obtain ⟨j,rfl⟩ := push_onto (j:=i) x (Nat.le_refl a) (by rw [push_at];exact s)
  have l : a ≤ j := push_order.mp (by rw [push_at];exact s : μ a ≤ μ j)
  exact (v'.funded_iff w l q).mpr (u j l)
end Ins

end Table

end OmegaY.Normalization.Scale
