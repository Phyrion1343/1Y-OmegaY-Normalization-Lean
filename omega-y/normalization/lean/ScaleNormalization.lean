import ScaleAlgoRun

/-!
Verified total ω-Y normalization on the entire legal language, with the native rank, lexicographic order, interval isomorphism, and both converters.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion
open Expansion.Dynamics (Expr Generated)
/-- Reference executable for all heights. No step bound, width cutoff, or oracle. -/
def normalize (s : Expr) : Expr := Machine.result s

theorem normalize_eq (s : Expr) : normalize s = normal s := Machine.result_eq s

theorem normalization (s : Expr) :
    Generated (normalize s) ∧ rank (normalize s) = rank s ∧
      ∀ t : Expr, Generated t → rank t = rank s → t = normalize s := by
  rw [normalize_eq]; exact spec s

theorem normalize_iff (s t : Expr) :
    normalize s = t ↔ Generated t ∧ rank t = rank s := by
  rw [normalize_eq];exact normal_iff _ _

theorem normalize_fixed (s : Expr) : normalize s = s ↔ Generated s := by
  rw [normalize_eq];exact fixed s

@[simp] theorem normalize_twice (s : Expr) : normalize (normalize s) = normalize s :=
  (normalize_fixed _).mpr (normalization _).1

theorem normalize_greatest (s t : Expr) (h : rank t ≤ rank s) :
    t = normalize s ∨ Dynamics.Lex t (normalize s) := by
  rw [normalize_eq]; exact normalization_upper _ _ h

theorem normalize_equal (s t : Expr) :
    normalize s = normalize t ↔ rank s = rank t := by
  rw [normalize_eq,normalize_eq];exact equal_iff _ _

theorem normalize_lt (s t : Expr) :
    Dynamics.Lex (normalize s) (normalize t) ↔ rank s < rank t := by
  rw [normalize_eq,normalize_eq]; exact lt_iff _ _

theorem normalize_iso (s t : Expr) :
    normalize s = normalize t ↔ Nonempty (properLt s ≃r properLt t) := by
  rw [normalize_eq,normalize_eq]; exact normal_iff_iso _ _

theorem normalize_low (s : Expr) (h : Bridge.accepted s = true) :
    Bridge.normalizeLow s = normalize s := by
  have v := Bridge.normalizeLow_spec s ((Bridge.accepted_iff s).mp h)
  exact (normalization _).2.2 _ v.1 v.2.1

theorem normalize_convert (s : Expr) (y : ZeroY.Expr) (h : Bridge.omegaToY s = some y) :
    (Bridge.encode y).val = normalize s := by
  rw [normalize_eq];exact Bridge.omega_round _ h

def isStandard (s : Expr) : Bool :=
  let R := Machine.input s
  (Machine.locate R.cols R.n).isNone

theorem isStandard_iff (s : Expr) : isStandard s = true ↔ Generated s := by
  rw [isStandard,Option.isNone_iff_eq_none]
  exact (Machine.stop_iff (Machine.input_ok s) (code_order s)).trans (return_iff s)

theorem isStandard_eq (s : Expr) : isStandard s = standard s.val :=
  Bool.eq_iff_iff.mpr ((isStandard_iff s).trans (standard_iff s).symm)

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.normalization
#print axioms OmegaY.Normalization.Scale.normalize_iff
#print axioms OmegaY.Normalization.Scale.normalize_fixed
#print axioms OmegaY.Normalization.Scale.normalize_twice
#print axioms OmegaY.Normalization.Scale.normalize_greatest
#print axioms OmegaY.Normalization.Scale.normalize_equal
#print axioms OmegaY.Normalization.Scale.normalize_lt
#print axioms OmegaY.Normalization.Scale.normalize_iso
#print axioms OmegaY.Normalization.Scale.normalize_low
#print axioms OmegaY.Normalization.Scale.normalize_convert
#print axioms OmegaY.Normalization.Scale.isStandard_eq
