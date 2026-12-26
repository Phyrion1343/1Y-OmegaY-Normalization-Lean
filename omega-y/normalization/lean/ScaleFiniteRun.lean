import ScaleLineage

/-!
Correctness of finite execution traces. The strategy is the earliest failure with the shortest period.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion Expansion.Dynamics
variable {s t : Expr} {A B X : Table}
namespace Table

/-- The strategy used once the bounded acceleration phase has ended. -/
def CoreStep (A B : Table) := ∃ u : Gate A,
  Shortest A u.a u.m u.last ∧ Rewrite u true B

/-- Includes all admissible local controllers and full virtual contractions. -/
def Edit (A B : Table) :=
  (∃ (u : Gate A) (protect : Bool), Rewrite u protect B) ∨
  (∃ x K a, ∃ p : Peak B x K a, B.n = x+1 ∧ Ordered B ∧ Virtual p A)

abbrev Edits := Relation.ReflTransGen Edit

theorem CoreStep.edit (h : CoreStep A B) : Edit A B := by
  obtain ⟨u,_,w⟩ := h
  exact .inl ⟨u,true,w⟩

theorem CoreStep.exists_iff (o : Ordered A) : (∃ B, CoreStep A B) ↔ ¬Regular A := by
  constructor
  · rintro ⟨_,u,_,_⟩ h
    exact h u.excess.period
  intro v
  obtain ⟨a,m,t,h⟩ := not_regular v
  obtain ⟨u,e,g,j⟩ := h.gate o
  obtain ⟨B,w⟩ := Rewrite.exists_for u true
  exact ⟨B,u,by rwa [e,g,j],w⟩

theorem Edit.change (h : Edit A B) : ∃ x, Change A B x := by
  rcases h with ⟨u,_,w⟩|⟨x,_,_,p,b,o,v⟩
  · exact ⟨_,w.correct⟩
  exact ⟨x,o,p.down_same.symm.trans (v.start.symm.restrict (Nat.le_succ _)),
    v.start.symm.short p.lt_down,(v.equal b).symm⟩

theorem Edits.preserve (o : Ordered A) (h : Edits A B) : Ordered B ∧ B.rho = A.rho := by
  induction h with
  | refl => exact ⟨o,rfl⟩
  | tail _ t ih =>
    obtain ⟨_,f⟩ := Edit.change t
    exact ⟨f.valid,f.rank.trans ih.2⟩
theorem Edits.normal (h : Edits (code s) B) (w : ¬∃ C, CoreStep B C) :
    B = code (normal s) := by
  obtain ⟨o,e⟩ := h.preserve (code_order _)
  obtain ⟨t,rfl⟩ := o.represent
  have v : Regular (code t) := Classical.byContradiction
    fun n => w ((CoreStep.exists_iff o).mpr n)
  rw [code_rank,code_rank] at e
  rw [(normal_iff _ _).mpr ⟨(return_iff t).mp v,e⟩]

end Table

theorem no_step_iff (s : Expr) :
    (¬∃ B, Table.CoreStep (code s) B) ↔ standard s = true := by
  rw [Table.CoreStep.exists_iff (code_order _),not_not,return_iff,standard_iff]

theorem terminating_correct (h : Table.Edits (code s) (code t)) (z : standard t = true) :
    normal s = t := code_injective (h.normal ((no_step_iff t).mpr z)).symm

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.no_step_iff
#print axioms OmegaY.Normalization.Scale.terminating_correct
