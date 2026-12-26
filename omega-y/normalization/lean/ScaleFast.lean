import ScaleAlgoPolicy

/-!
Total executable with weighted input, a moving controller, local shortcuts and verified contraction of complete virtual copies.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion.Dynamics (Expr Generated)
open Machine
def output (s : Expr) (budget : ℕ) : List Nat :=
  readQuick (accelerated budget (quickStart s))

theorem output_eq (s : Expr) (budget : ℕ) : output s budget = (normal s).val := by
  rw [output,readQuick_eq]
  exact (accelerated_ok budget _ _ (quickInput_ok s) .refl).read

def withBudget (s : Expr) (budget : ℕ) : Expr :=
  ⟨output s budget,by rw [output_eq];exact (normal s).property⟩

theorem withBudget_eq (s : Expr) (budget : ℕ) : withBudget s budget = normalize s := by
  rw [normalize_eq];exact Subtype.ext (output_eq s budget)

theorem budget_independent (s : Expr) (m n : ℕ) : withBudget s m = withBudget s n := by
  rw [withBudget_eq,withBudget_eq]

/-- Same shortcut allowance as the browser implementation. -/
def normalizeFast (s : Expr) := withBudget s (2048+64*len s)

theorem normalizeFast_eq (s : Expr) : normalizeFast s = normalize s := withBudget_eq _ _

theorem normalizeFast_spec (s : Expr) :
    Generated (normalizeFast s) ∧ rank (normalizeFast s) = rank s ∧
      ∀ t : Expr, Generated t → rank t = rank s → t = normalizeFast s := by
  rw [normalizeFast_eq];exact normalization s

theorem normalizeFast_iso (s t : Expr) :
    normalizeFast s = normalizeFast t ↔ Nonempty (properLt s ≃r properLt t) := by
  rw [normalizeFast_eq,normalizeFast_eq];exact normalize_iso s t

theorem normalizeFast_round (s : Expr) (y : ZeroY.Expr) (h : Bridge.omegaToY s = some y) :
    (Bridge.encode y).val = normalizeFast s := by
  rw [normalizeFast_eq];exact normalize_convert s y h

def isStandardFast (s : Expr) : Bool :=
  let R := quickInput s
  (initialSite R.cols R.n).isNone

theorem isStandardFast_iff (s : Expr) : isStandardFast s = true ↔ Generated s := by
  have v := quickInput_ok s
  have z := initialSite_ok v.shows (code_order s)
  rw [isStandardFast,v.len,←return_iff]
  rcases h : initialSite (quickInput s).cols (code s).n with _|z'
  · rw [h] at z
    exact iff_of_true rfl z
  rw [h] at z
  obtain ⟨q,_⟩ := z
  exact iff_of_false (by simp) q.not_regular

theorem isStandardFast_eq (s : Expr) :
    isStandardFast s = standard s.val :=
  Bool.eq_iff_iff.mpr ((isStandardFast_iff s).trans (standard_iff s).symm)

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.withBudget_eq
#print axioms OmegaY.Normalization.Scale.budget_independent
#print axioms OmegaY.Normalization.Scale.normalizeFast_eq
#print axioms OmegaY.Normalization.Scale.normalizeFast_spec
#print axioms OmegaY.Normalization.Scale.normalizeFast_iso
#print axioms OmegaY.Normalization.Scale.normalizeFast_round
#print axioms OmegaY.Normalization.Scale.isStandardFast_eq
