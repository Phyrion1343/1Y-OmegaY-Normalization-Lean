import AlgoLarge

/-! # 1-Y normalization for all legal expressions

The operation in this interface is executable. Its specification uses the
original expansion relation and the original set of generated expressions.
No bound on widths, entries, layer numbers or rewrite counts is an input.
-/
namespace OneY.Normalization
open Numeric
open ZeroY (Expr ExprLt)
open Machine (normalizeLarge)
set_option autoImplicit false

/-- The computed representative is generated, has the same native rank,
and is the only generated expression at that rank. -/
theorem normalization (s : Expr) :
    Generated (normalizeLarge s) ∧ rank (normalizeLarge s) = rank s ∧
      ∀ t : Expr, Generated t → rank t = rank s → t = normalizeLarge s := by
  have h := Machine.normalizeLarge_spec s
  exact ⟨h.1,h.2,fun t g e => ((Machine.normalizeLarge_iff s t).mpr ⟨g,e⟩).symm⟩

/-- The initial segment strictly below the computed representative in
the lexicographic well-order has precisely the input's expansion rank. -/
theorem normalization_order_type (s : Expr) :
    IsWellFounded.rank GeneratedLt ⟨normalizeLarge s,(normalization s).1⟩ = rank s :=
  (generated_order_rank _).trans (normalization s).2.1

theorem normalization_fixed (s : Expr) : normalizeLarge s = s ↔ Generated s := by
  rw [Machine.normalizeLarge_eq,Machine.normalize_fixed]

theorem normalization_idempotent (s : Expr) :
    normalizeLarge (normalizeLarge s) = normalizeLarge s :=
  (normalization_fixed _).mpr (normalization s).1

theorem normalization_step {s t : Expr} (h : Step t s) :
    ExprLt (normalizeLarge t) (normalizeLarge s) :=
  (Machine.normalizeLarge_lt t s).mpr (step_lt h)

/-- Every standard word at or below the answer occurs as the normal
form of a descendant of the input, possibly the input itself. -/
theorem normalization_interval {s t : Expr} (g : Generated t) :
    (t = normalizeLarge s ∨ ExprLt t (normalizeLarge s)) ↔
      ∃ u : Expr, ExpansionPath s u ∧ normalizeLarge u = t := by
  have a := (normalization_fixed t).mpr g
  constructor
  · intro h
    have l : rank t ≤ rank s := by
      rcases h with e|e
      · rw [e];exact (normalization s).2.1.le
      have z := (Machine.normalizeLarge_lt t s).mp (by rwa [a])
      exact z.le
    obtain ⟨u,p,r⟩ := rank_interval s (rank t) l
    exact ⟨u,p,(Machine.normalizeLarge_iff u t).mpr ⟨g,r.symm⟩⟩
  rintro ⟨u,p,rfl⟩
  rcases (path_le p).eq_or_lt with h|h
  · exact Or.inl ((Machine.normalizeLarge_equal u s).mpr h)
  exact Or.inr ((Machine.normalizeLarge_lt u s).mpr h)

#print axioms normalization
#print axioms normalization_order_type
#print axioms normalization_fixed
#print axioms normalization_idempotent
#print axioms normalization_step
#print axioms normalization_interval

end OneY.Normalization
