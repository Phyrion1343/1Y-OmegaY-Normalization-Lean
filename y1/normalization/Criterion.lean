import Growing

/-! # The remaining criterion for total correctness -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B : Table}

def Bounded := ∀ s, March s → ∃ m, ∀ i, (s i).n ≤ m

theorem Bounded.terminates (h : Bounded) : WellFounded (flip CoreStep) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f,g⟩
  have v : March f := g
  obtain ⟨m,w⟩ := h f v
  obtain ⟨i,t⟩ := v.unbounded m
  exact Nat.not_le_of_lt t (w i)

abbrev Run := Relation.ReflTransGen CoreStep

theorem Run.edits (h : Run A B) : Edits A B := by
  induction h with
  | refl => exact .refl
  | tail _ t ih => exact ih.tail (CoreStep.edit t)

theorem Bounded.finishes (h : Bounded) (A : Table) :
    ∃ B, Run A B ∧ ¬∃ C, CoreStep B C := by
  induction A using h.terminates.induction with
  | h A ih =>
    by_cases v : ∃ C, CoreStep A C
    · obtain ⟨C,t⟩ := v
      obtain ⟨B,u,w⟩ := ih C t
      exact ⟨B,Relation.ReflTransGen.head t u,w⟩
    exact ⟨A,.refl,v⟩

theorem Bounded.completes (h : Bounded) (s : ZeroY.Expr) {A : Table} (u : Edits (code s) A) :
    Run A (code (normalForm s)) := by
  obtain ⟨B,r,w⟩ := h.finishes A
  rw [← Edits.normal (u.trans r.edits) w];exact r

end OneY.Normalization.Table
