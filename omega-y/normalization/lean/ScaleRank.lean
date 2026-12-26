import ScaleDiagonal

/-!
Well-foundedness of the auxiliary relation, monotonicity under
ancestry embedding, and equality with native expansion rank for
every legal input (including the nonstandard ones).
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
open Expansion
open Expansion.Dynamics (Expr)
theorem accessible_code (s : Expr) : Acc Goes (code s) := by
  induction s using omegaY_step_wellFounded.induction with
  | h s ih =>
    constructor
    intro X e
    obtain ⟨t,p,rfl⟩ := table_step e
    exact ih _ p

theorem accessible_of_into {A B : Table} (h : Into A B) (g : Acc Desc B) : Acc Goes A := by
  induction g generalizing A with
  | intro B a ih =>
    constructor
    intro X t
    obtain ⟨Y,d,e⟩ := simulate (.intro _ a) h t
    exact ih Y d e

theorem wellFounded : WellFounded Goes := by
  constructor
  intro A
  obtain ⟨s,h⟩ := diagonal A
  exact accessible_of_into h (accessible_code s).transGen

scoped instance tableWF : IsWellFounded Table Goes := ⟨wellFounded⟩
noncomputable def rho : Table → Ordinal.{0} := IsWellFounded.rank Goes
theorem rho_eq (A : Table) :
    A.rho = ⨆ B : {B // Goes B A}, Order.succ B.val.rho :=
  IsWellFounded.rank_eq Goes A

variable {A B C : Table}

theorem step_lt (h : Goes A B) : A.rho < B.rho := IsWellFounded.rank_lt_of_rel h

theorem desc_lt (h : Desc A B) : A.rho < B.rho := by
  induction h with
  | single h => exact step_lt h
  | tail _ h ih => exact lt_trans ih (step_lt h)

theorem le_of_children {o : Ordinal.{0}} (h : ∀ X, Goes X A → X.rho < o) : A.rho ≤ o := by
  apply not_lt.mp
  rw [rho_eq,Ordinal.lt_iSup_iff]
  rintro ⟨⟨X,g⟩,p⟩
  exact not_le.mpr (h _ g) (Order.lt_succ_iff.mp p)

theorem take_le (A : Table) (m : Nat) : (A.take m).rho ≤ A.rho := by
  rcases Nat.lt_or_ge m A.n with l|l
  · exact le_of_lt (desc_lt (desc_take l))
  · rw [take_long l]

theorem Into.le (h : Into A B) : A.rho ≤ B.rho := by
  induction A using wellFounded.induction generalizing B with
  | h A ih =>
    apply le_of_children
    intro X t
    obtain ⟨Y,g,e⟩ := simulate (wellFounded.transGen.apply _) h t
    exact lt_of_le_of_lt (ih _ t e) (desc_lt g)

theorem code_rank (s : Expr) : (code s).rho = rank s := by
  induction s using omegaY_step_wellFounded.induction with
  | h s ih =>
    apply le_antisymm
    · apply le_of_children
      intro X t
      obtain ⟨u,hp,rfl⟩ := table_step t
      rw [ih _ hp]
      exact OmegaY.Normalization.step_lt hp
    · apply OmegaY.Normalization.le_of_steps
      intro t hp
      rw [← ih _ hp]
      exact step_lt (step_table hp)

theorem same_rank {s t : Expr} (a : (code s).rho = (code t).rho) : rank s = rank t := by
  rwa [code_rank,code_rank] at a

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.wellFounded
#print axioms OmegaY.Normalization.Scale.Table.Into.le
#print axioms OmegaY.Normalization.Scale.Table.code_rank
