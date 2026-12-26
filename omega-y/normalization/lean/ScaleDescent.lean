import ScaleActual

/-!
All seams at a fixed width terminate. Count the finite set of
requirements separately for each ancestor. The parent loses a bit
and every later count stays constant.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

noncomputable def slots (A : Table) (x i : ℕ) : Finset Addr :=
  ((A.finite x).subset (t:={h | A h i x}) (fun _ e => ⟨i,e⟩)).toFinset

@[simp] theorem mem_slots : h ∈ A.slots x i ↔ A h i x := by simp [slots]

def Drops (x n : ℕ) (B A : Table) : Prop :=
  ∃ a, a < n ∧ (B.slots x a).card < (A.slots x a).card ∧
    ∀ j, a < j → j < n → (B.slots x j).card = (A.slots x j).card

theorem drops_wf (x n : ℕ) : WellFounded (Drops x n) := by
  induction n with
  | zero =>
    exact ⟨fun A => Acc.intro _ fun _ ⟨a,k,_⟩ => (Nat.not_lt_zero _ k).elim⟩
  | succ n ih =>
    apply Subrelation.wf _ (InvImage.wf (fun A : Table => ((A.slots x n).card,A))
      (wellFounded_lt.prod_lex ih))
    rintro B A ⟨a,k,l,f⟩
    change Prod.Lex _ _ ((B.slots x n).card,B) ((A.slots x n).card,A)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with rfl|z
    · exact .left _ _ l
    rw [f n z (Nat.lt_succ_self _)]
    exact .right _ ⟨a,z,l,fun j r y => f j r (Nat.lt_succ_of_lt y)⟩

theorem Peak.drops (p : A.Peak x h a) : Drops x x p.down A := by
  refine ⟨a,p.left,Finset.card_lt_card ⟨?_,?_⟩,?_⟩
  · intro g v
    exact mem_slots.mpr ((p.right_iff le_rfl).mp (mem_slots.mp v)).1
  · intro s
    exact lt_irrefl _ ((p.right_iff le_rfl).mp (mem_slots.mp (s (mem_slots.mpr p.bit)))).2
  intro j t _
  exact congrArg Finset.card (Finset.ext fun g =>
    mem_slots.trans ((p.far_iff t).trans mem_slots.symm))

theorem last_induction {C : Table → Prop} (A : Table) (x : ℕ)
    (zero : ∀ A : Table, A.Blank x → C A)
    (succ : ∀ {A : Table} {h a}, ∀ p : A.Peak x h a, C p.down → C A) : C A := by
  induction A using (drops_wf x x).induction with
  | h A ih =>
    rcases A.split_last x with b|⟨g,i,p⟩
    · exact zero _ b
    exact succ p (ih p.down p.drops)

end Table

end OmegaY.Normalization.Scale
