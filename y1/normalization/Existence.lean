import Cover
import Diagonal

/-!
# Unconditional existence and uniqueness for the actual 1-Y relation

The construction here is classical. It specifies the unique result of
normalization, independently of any particular algorithm for computing it.
-/
namespace OneY.Normalization
open Numeric
open ZeroY (Expr ExprLt)
set_option autoImplicit false

theorem seed_bound_of_layers (s : Expr) {m : Nat} (h : LayerBound s m) :
    rank s < rank (Expr.seed (m+1)) :=
  lt_of_le_of_lt (rank_le_of_embeds (embeds_diagonal s h))
    (step_lt (step_iff_nonempty.mpr ⟨by simp [Expr.seed],length s,rfl⟩))

theorem seed_bound (s : Expr) :
    rank s < rank (Expr.seed (sequenceBound s.values-1+1)) :=
  seed_bound_of_layers s (layer_bound s)

/-- For every legal word, including the empty word, there is exactly one
standard word of the same ordinal rank under the lifted expansion. -/
theorem exists_unique_normal (s : Expr) : ∃! t, IsNormalForm s t :=
  (exists_unique_iff_seed_bound s).mpr ⟨_, (seed_bound s).le⟩

noncomputable def normalForm (s : Expr) : Expr := (exists_unique_normal s).choose

theorem spec (s : Expr) : IsNormalForm s (normalForm s) :=
  (exists_unique_normal s).choose_spec.1

theorem standard (s : Expr) : Generated (normalForm s) := (spec s).1

@[simp] theorem rank_normalForm (s : Expr) : rank (normalForm s) = rank s := (spec s).2

theorem normalForm_eq_iff (s t : Expr) : normalForm s = t ↔ IsNormalForm s t :=
  ⟨fun h => h ▸ spec s, unique (spec s)⟩

@[simp] theorem fixed_iff (s : Expr) : normalForm s = s ↔ Generated s :=
  ⟨fun h => h ▸ standard s,fun h => unique (spec s) (id_on_standard h)⟩

@[simp] theorem idempotent (s : Expr) : normalForm (normalForm s) = normalForm s :=
  (fixed_iff _).mpr (standard s)

theorem same_iff (s t : Expr) : normalForm s = normalForm t ↔ rank s = rank t :=
  (equal_forms (spec s) (spec t)).symm

theorem less_iff (s t : Expr) : ExprLt (normalForm s) (normalForm t) ↔ rank s < rank t :=
  (compare_forms (spec s) (spec t)).symm

theorem step_decreases {s t : Expr} (h : Step t s) :
    ExprLt (normalForm t) (normalForm s) := (less_iff t s).mpr (step_lt h)

theorem generated_wf : WellFounded GeneratedLt := (generated_strictWellOrder wf).wellFounded

scoped instance generatedWF : IsWellFounded GeneratedExpr GeneratedLt := ⟨generated_wf⟩

/-- The two ordinal interpretations agree on standard words. -/
theorem generated_order_rank (s : GeneratedExpr) :
    IsWellFounded.rank GeneratedLt s = rank s.1 := by
  induction s using generated_wf.induction with
  | h s ih =>
    apply le_antisymm
    · apply not_lt.mp
      intro lt
      rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at lt
      obtain ⟨⟨t, st⟩, ht⟩ := lt
      have l := (generated_rank_lt t.2 s.2).mpr st
      rw [← ih t st] at l
      exact (not_le.mpr l) (Order.lt_succ_iff.mp ht)
    · apply rank_le_of_children
      intro t ht
      have gt : Generated t := path_generated s.2 (path_of_step ht)
      let u : GeneratedExpr := ⟨t, gt⟩
      have us : GeneratedLt u s := (generated_rank_lt gt s.2).mp (step_lt ht)
      have l := IsWellFounded.rank_lt_of_rel us
      rw [ih u us] at l
      exact l

/-- In particular normalForm is the standard word at the exact ordinal
position specified by the input's expansion rank. -/
theorem normalForm_order_rank (s : Expr) :
    IsWellFounded.rank GeneratedLt ⟨normalForm s,standard s⟩ = rank s :=
  (generated_order_rank _).trans (rank_normalForm _)

end OneY.Normalization

#print axioms OneY.Normalization.exists_unique_normal
#print axioms OneY.Normalization.normalForm_order_rank
#print axioms OneY.Normalization.idempotent
#print axioms OneY.Normalization.less_iff
