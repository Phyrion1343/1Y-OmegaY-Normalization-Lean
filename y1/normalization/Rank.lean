import OneYTruth.ActualWellOrdering
import Mathlib.SetTheory.Ordinal.Rank

/-!
# The rank used by the 1-Y normalization project

This file imports the well-foundedness of the actual lifted expansion.
It proves uniqueness, the absence of gaps in the ranks represented by
standard words, and rank preservation for cofinal tails. The last criterion
reduces existence for arbitrary words to a seed bound. Diagonal.lean and
Existence.lean prove that bound. Y1Normalization.lean states the main
results for the executable Lean algorithm.
-/
namespace OneY.Normalization
open OneY.Numeric
open ZeroY (Expr ExprLt)
set_option autoImplicit false

theorem wf : WellFounded Step := OneYTruth.WellOrdering.expansion_wellFounded

scoped instance stepWF : IsWellFounded Expr Step := ⟨wf⟩

noncomputable def rank : Expr → Ordinal.{0} := IsWellFounded.rank Step

theorem rank_eq (s : Expr) :
    rank s = ⨆ t : { t // Step t s }, Order.succ (rank t.val) :=
  IsWellFounded.rank_eq Step s

variable {x y z : Expr}

theorem step_lt (h : Step x y) : rank x < rank y := IsWellFounded.rank_lt_of_rel h

theorem descent_lt (h : StrictDescent x y) : rank x < rank y := by
  induction h with
  | single h => exact step_lt h
  | tail _ h ih => exact lt_trans ih (step_lt h)

theorem path_le (h : ExpansionPath y x) : rank x ≤ rank y := by
  rcases h.eq_or_strictDescent with e | d
  · rw [e]
  · exact le_of_lt (descent_lt d)

theorem path_of_step (h : Step x y) : ExpansionPath y x :=
  path_of_strictDescent (.single h)

theorem rank_le_of_children {o : Ordinal.{0}} (h : ∀ t, Step t x → rank t < o) :
    rank x ≤ o := by
  apply not_lt.mp
  rw [rank_eq, Ordinal.lt_iSup_iff]
  rintro ⟨⟨t,ht⟩,ho⟩
  exact not_le.mpr (h t ht) (Order.lt_succ_iff.mp ho)

theorem lt_iff_step {o : Ordinal.{0}} : o < rank x ↔ ∃ t, Step t x ∧ o ≤ rank t := by
  constructor
  · intro h
    rw [rank_eq, Ordinal.lt_iSup_iff] at h
    obtain ⟨⟨t,ht⟩,e⟩ := h
    exact ⟨t,ht,Order.lt_succ_iff.mp e⟩
  · rintro ⟨t,ht,e⟩
    exact lt_of_le_of_lt e (step_lt ht)

/-- Every ordinal at most the rank of a word occurs along a finite path from it. -/
theorem rank_interval (x : Expr) (o : Ordinal.{0}) (h : o ≤ rank x) :
    ∃ t, ExpansionPath x t ∧ rank t = o := by
  induction x using wf.induction with
  | h x ih =>
    rcases lt_or_eq_of_le h with lt | e
    · obtain ⟨y,ys,hy⟩ := lt_iff_step.mp lt
      obtain ⟨t,p,et⟩ := ih y ys hy
      exact ⟨t,(path_of_step ys).trans p,et⟩
    · exact ⟨x,.refl _,e.symm⟩

theorem path_generated (s : Generated x) (p : ExpansionPath x y) : Generated y := by
  obtain ⟨n,r⟩ := s
  exact ⟨n,r.trans p⟩

theorem generated_rank_lt (sx : Generated x) (sy : Generated y) :
    rank x < rank y ↔ ExprLt x y := by
  have e := generated_exprLt_iff wf ⟨x,sx⟩ ⟨y,sy⟩
  change ExprLt x y ↔ StrictDescent x y at e
  constructor
  · intro h
    rcases ZeroY.exprLt_trichotomy x y with he | hab | hba
    · exact False.elim ((ne_of_lt h) (congrArg rank he))
    · exact hab
    · have rev := generated_exprLt_iff wf ⟨y,sy⟩ ⟨x,sx⟩
      exact False.elim ((not_lt.mpr h.le) (descent_lt (rev.mp hba)))
  · intro h
    exact descent_lt (e.mp h)

theorem generated_unique (sx : Generated x) (sy : Generated y) (e : rank x = rank y) :
    x = y := by
  rcases ZeroY.exprLt_trichotomy x y with h | h | h
  · exact h
  · exact False.elim (ne_of_lt ((generated_rank_lt sx sy).mpr h) e)
  · exact False.elim (ne_of_lt ((generated_rank_lt sy sx).mpr h) e.symm)

/-- An exact normalization includes both conditions. -/
def IsNormalForm (s t : Expr) : Prop := Generated t ∧ rank t = rank s

theorem unique (h : IsNormalForm x y) (g : IsNormalForm x z) : y = z :=
  generated_unique h.1 g.1 (h.2.trans g.2.symm)

theorem id_on_standard (s : Generated x) : IsNormalForm x x := ⟨s,rfl⟩

theorem compare_forms (h : IsNormalForm x y) {x' y' : Expr} (g : IsNormalForm x' y') :
    rank x < rank x' ↔ ExprLt y y' := by
  rw [← h.2, ← g.2]
  exact generated_rank_lt h.1 g.1

theorem equal_forms (h : IsNormalForm x y) {x' y' : Expr} (g : IsNormalForm x' y') :
    rank x = rank x' ↔ y = y' := by
  rw [← h.2, ← g.2]
  exact ⟨generated_unique h.1 g.1,congrArg rank⟩

theorem exists_unique_of_bound (sy : Generated y) (h : rank x ≤ rank y) :
    ∃! t, IsNormalForm x t := by
  obtain ⟨t,p,e⟩ := rank_interval y (rank x) h
  exact ⟨t,⟨path_generated sy p,e⟩,fun u g => unique g ⟨path_generated sy p,e⟩⟩

theorem exists_unique_iff_seed_bound (s : Expr) :
    (∃! t, IsNormalForm s t) ↔ ∃ n, rank s ≤ rank (Expr.seed (n+1)) := by
  constructor
  · rintro ⟨t,ht,_⟩
    obtain ⟨n,hp⟩ := (generated_iff_nontrivial_seed t).mp ht.1
    exact ⟨n,ht.2 ▸ path_le hp⟩
  · rintro ⟨n,h⟩
    exact exists_unique_of_bound ⟨n+1,.refl _⟩ h

/-- A right word which covers every immediate descent on the left has
at least the left rank. The covering relation need not be given a rank. -/
theorem cover {R : Expr → Expr → Prop}
    (simulate : ∀ {s t}, R s t → ∀ u, Step u s → ∃ v, StrictDescent v t ∧ R u v)
    (h : R x y) : rank x ≤ rank y := by
  induction x using wf.induction generalizing y with
  | h x ih =>
    apply rank_le_of_children
    intro u su
    obtain ⟨v,d,g⟩ := simulate h u su
    exact lt_of_le_of_lt (ih u su g) (descent_lt d)

theorem rank_of_cofinal_steps
    (hxy : ∀ t, Step t x → ∃ u, Step u y ∧ ExpansionPath u t)
    (hyx : ∀ u, Step u y → ∃ t, Step t x ∧ ExpansionPath t u) :
    rank x = rank y := by
  apply le_antisymm
  · apply rank_le_of_children
    intro t ht
    obtain ⟨u,su,p⟩ := hxy t ht
    exact lt_of_le_of_lt (path_le p) (step_lt su)
  · apply rank_le_of_children
    intro u hu
    obtain ⟨t,st,p⟩ := hyx u hu
    exact lt_of_le_of_lt (path_le p) (step_lt st)

/-- The form with a virtual block retained has a shifted fundamental
sequence. This theorem explains exactly why removing the block is sound
once the displayed identity of all expansions has been established. -/
theorem shifted_expansions (hx : x.values ≠ []) (hy : y.values ≠ []) (d : Nat)
    (shift : ∀ n, expand x n = expand y (n+d)) : rank x = rank y := by
  apply rank_of_cofinal_steps
  · intro t ht
    obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp ht
    refine ⟨expand y (n+d),step_iff_nonempty.mpr ⟨hy,n+d,rfl⟩,?_⟩
    rw [shift n]
    exact .refl _
  · intro u hu
    obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp hu
    refine ⟨expand x n,step_iff_nonempty.mpr ⟨hx,n,rfl⟩,?_⟩
    rw [shift n]
    exact expand_reaches_earlier _ (Nat.le_add_right n d)

theorem of_shift (hx : x.values ≠ []) (hy : y.values ≠ []) (d : Nat)
    (shift : ∀ n, expand x n = expand y (n+d)) (s : Generated y) :
    IsNormalForm x y :=
  ⟨s,(shifted_expansions hx hy d shift).symm⟩

end OneY.Normalization

#print axioms OneY.Normalization.generated_unique
#print axioms OneY.Normalization.exists_unique_iff_seed_bound
#print axioms OneY.Normalization.cover
#print axioms OneY.Normalization.of_shift
