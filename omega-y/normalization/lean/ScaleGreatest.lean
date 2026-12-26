import ScaleAbove

/-!
Normal forms are the greatest legal words of their rank, using the native expansion rank throughout.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion Expansion.Dynamics
variable {s t : Expr} {A B : Table} {i j k m n x : ℕ}
theorem standard_lt_rank (gs : Generated s) (l : Dynamics.Lex s t) : rank s < rank t := by
  have p := (reaches_standard_iff gs).mpr (lex_asymm l)
  exact desc_lt (p.eq_or_desc.resolve_left (fun e => by subst t;exact lex_asymm l l))

theorem normalization_upper (s t : Expr) (le : rank t ≤ rank s) :
    t = normal s ∨ Dynamics.Lex t (normal s) := by
  rcases lex_trichotomy t (normal s) with a|e|b
  · exact .inr a
  · exact .inl e
  have h := standard_lt_rank (spec s).1 b
  rw [(spec s).2.1] at h
  exact (not_lt_of_ge le h).elim

theorem standard_iff_maximal (s : Expr) :
    Generated s ↔ ∀ t : Expr, rank t = rank s → ¬ Dynamics.Lex s t := by
  constructor
  · exact fun gs _ l e => (standard_lt_rank gs e).ne l.symm
  intro a
  rcases normalization_upper s s le_rfl with e|l
  · exact (fixed s).mp e.symm
  exact (a _ (spec s).2.1 l).elim

theorem standard_iff_greatest (s : Expr) :
    Generated s ↔ ∀ t : Expr, rank t ≤ rank s → ¬ Dynamics.Lex s t := by
  constructor
  · exact fun gs _ l e => not_lt_of_ge l (standard_lt_rank gs e)
  intro a
  exact (standard_iff_maximal s).mpr fun t e => a t e.le

theorem standard_iff_reachable_from_above (s : Expr) :
    Generated s ↔ ∀ t : Expr, Dynamics.Lex s t → Dynamics.Path t s := by
  constructor
  · exact fun gs _ l => (reaches_standard_iff gs).mpr (lex_asymm l)
  intro a
  apply (standard_iff_maximal s).mpr
  intro t e l
  exact (desc_lt ((a t l).eq_or_desc.resolve_left
    (fun u => by subst t;exact lex_asymm l l))).ne e.symm

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.standard_lt_rank
#print axioms OmegaY.Normalization.Scale.standard_iff_maximal
#print axioms OmegaY.Normalization.Scale.standard_iff_greatest
#print axioms OmegaY.Normalization.Scale.standard_iff_reachable_from_above
