import Reindex

/-! # Exact interval transfer beyond an independent insertion -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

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
  exact degree.map μ (fun ⦃j⦄ e c => ⟨push_mono _ _ e,v'.child.mpr c⟩)
    (fun ⦃_ _⦄ _ _ _ _ e => (push_inj _ _).mp e)

theorem clean_base (l : a ≤ i) (u : i ≤ t) :
    Clean B (μ i) .base (μ t) ↔ Clean A i .base t := by
  rw [push_right _ l,push_right _ (Nat.le_trans l u)]
  constructor
  · intro e r d j s g _ b
    exact e (Nat.add_le_add_right s x) (by omega) (fun _ => trivial)
      ((v'.over (Nat.le_trans l s)).mpr b)
  intro e r d j s g _ b
  have := b.start
  have z : Over A (r-x) d (j-x) := (v'.over (by omega : a ≤ r-x)).mp
    (by rw [Nat.sub_add_cancel (by omega : x ≤ r),Nat.sub_add_cancel (by omega : x ≤ j)];exact b)
  exact e (by omega) (by omega) (fun _ => trivial) z

theorem clean_bar (l : a ≤ i) (u : i ≤ t) :
    Clean B (μ i) (h.map μ) (μ t) ↔ Clean A i h t := by
  cases h with
  | base => exact v'.clean_base l u
  | row K q => exact v'.pass l u

theorem locked_bar (l : a ≤ i) (u : i ≤ t) (q : ∀ j, p₀ (μ j) = o j) :
    Locked B p₀ (μ i) (μ t) ↔ Locked A o i t := by
  constructor
  · intro m
    obtain ⟨K,r,f,y⟩ := m.highest
    have e := v'.free.undo (root f.bit)
    refine ⟨v'.child.mp m.child,⟨K,π r,v'.peaks.mp (by rw [e];exact f),?_⟩,?_⟩
    · rw [← q,← q i,e];exact y
    intro j u' z
    exact (v'.stops (Nat.le_trans l u)).mp (m.ends (v'.contains.mpr u') (by rw [q,q,z]))
  intro m
  obtain ⟨K,r,f,y⟩ := m.highest
  refine ⟨v'.child.mpr m.child,⟨_,_,v'.peaks.mpr f,by rw [q,q];exact y⟩,?_⟩
  intro j u' z
  have e := v'.kept' u'
  have b := m.ends (j:=π j) (v'.contains.mp (by rw [e];exact u')) (by rw [← q,← q i,e,z])
  have r' := (v'.stops (Nat.le_trans l u)).mpr b
  rwa [e] at r'


theorem paid_bar (l : a ≤ i) (u : i ≤ t) (q : ∀ j, p₀ (μ j) = o j) :
    Paid B p₀ D M L (μ i) (h.map μ) (μ t) ↔ Paid A o D M L i h t := by
  constructor
  · intro p
    exact p.move (Nat.le_of_eq (v'.degree_eq l t).symm)
      (fun _ => (v'.locked_bar l u q).mp) (v'.clean_bar l u).mp
      (fun _ => Nat.le_of_eq (v'.gauge l D M L))
  intro p
  exact p.move (Nat.le_of_eq (v'.degree_eq l t))
    (fun _ => (v'.locked_bar l u q).mpr) (v'.clean_bar l u).mpr
    (fun _ => Nat.le_of_eq (v'.gauge l D M L).symm)

theorem funded_iff (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    Funded B p₀ n M L g (μ i) ↔ Funded A o n M L g i := by
  constructor
  · intro f h t z e
    have p := (v'.span_bar l q).mpr z
    apply (v'.paid_bar l (Nat.le_of_lt z.lt) q).mp
    exact f p (by rw [Bar.grade_eq q (v'.fee_eq l q n)];exact e)
  intro f h t z e
  obtain ⟨b,rfl⟩ := v'.at_bar (Bar.allowed_of_valid z.valid)
  obtain ⟨j,rfl⟩ := push_onto x l (Nat.le_of_lt z.lt)
  have p := (v'.span_bar l q).mp z
  apply (v'.paid_bar l (Nat.le_of_lt p.lt) q).mpr
  rw [Bar.grade_eq q (v'.fee_eq l q n)] at e
  exact f p e

theorem funded_at (q : ∀ j, p₀ (μ j) = o j)
    (u : ∀ j, a ≤ j → Funded A o n M L g j)
    (s : a+x ≤ i) : Funded B p₀ n M L g i := by
  obtain ⟨j,rfl⟩ := push_onto (j:=i) x (Nat.le_refl a) (by rw [push_base];exact s)
  have l : a ≤ j := push_order.mp (by rw [push_base];exact s : μ a ≤ μ j)
  exact (v'.funded_iff l q).mpr (u j l)
end Ins

end OneY.Normalization.Table
