import ScaleFast

/-!
Decide the mathematical claims in a normalization or translation record.
The checker receives legal words and a Boolean standardness claim. It uses no
browser search history, step bound, numerical cutoff or supplied certificate of rank.
-/
namespace OmegaY.Normalization.Review
open Expansion Dynamics
open Bridge (ry omegaToY)
open OneY.Normalization.Machine (normalizeLarge)
set_option autoImplicit false

inductive Claim where
  | normalize (source result : Expr) (standard : Bool)
  | fromOne (source one : ZeroY.Expr) (omega : Expr) (standard : Bool)
  | fromOmega (source omega : Expr) (one : ZeroY.Expr) (standard : Bool)
  | outside (source : Expr)

def Accurate : Claim → Prop
  | .normalize s w b =>
    Generated w ∧ rank w = rank s ∧ (b = true ↔ Generated s)
  | .fromOne s y w b =>
    OneY.Numeric.Generated y ∧ ry y = ry s ∧ (b = true ↔ OneY.Numeric.Generated s) ∧
      Generated w ∧ rank w = ry s
  | .fromOmega s w y b =>
    Generated w ∧ rank w = rank s ∧ (b = true ↔ Generated s) ∧
      OneY.Numeric.Generated y ∧ ry y = rank s
  | .outside s => ¬ ∃ y : ZeroY.Expr, ry y = rank s

def matchesOne (s : Expr) (y : ZeroY.Expr) : Bool :=
  match omegaToY s with
  | none => false
  | some v => v.values == y.values

def accept : Claim → Bool
  | .normalize s w b =>
    (Scale.normalizeFast s).val == w.val && b == Scale.isStandardFast s
  | .fromOne s y w b =>
    let a := (normalizeLarge s).values
    a == y.values && b == (a == s.values) && Scale.isStandardFast w && matchesOne w y
  | .fromOmega s w y b =>
    (Scale.normalizeFast s).val == w.val && b == Scale.isStandardFast s && matchesOne s y
  | .outside s => !(Bridge.accepted s)

theorem flag_iff {P : Prop} {c : Bool} (b : Bool) (e : c = true ↔ P) :
    (b == c) = true ↔ (b = true ↔ P) := by
  rw [beq_iff_eq,Bool.eq_iff_iff,e]

theorem word_iff (s w : Expr) :
    ((Scale.normalizeFast s).val == w.val) = true ↔ Generated w ∧ rank w = rank s := by
  rw [beq_iff_eq,Scale.normalizeFast_eq,← Scale.normalize_iff]
  exact ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩

theorem one_eq (s y : ZeroY.Expr) :
    (s.values == y.values) = true ↔ s = y := by
  rw [beq_iff_eq]
  exact ⟨ZeroY.Expr.ext,fun h => by rw [h]⟩

theorem one_iff (s y : ZeroY.Expr) :
    ((normalizeLarge s).values == y.values) = true ↔
      OneY.Numeric.Generated y ∧ ry y = ry s := by
  have h := OneY.Normalization.normalization s
  rw [one_eq]
  constructor
  · rintro rfl
    exact ⟨h.1,h.2.1⟩
  rintro ⟨g,e⟩
  exact (h.2.2 _ g e).symm

theorem one_fixed (s : ZeroY.Expr) :
    ((normalizeLarge s).values == s.values) = true ↔ OneY.Numeric.Generated s := by
  rw [one_iff]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

theorem matchesOne_iff (s : Expr) (y : ZeroY.Expr) :
    matchesOne s y = true ↔ OneY.Numeric.Generated y ∧ ry y = rank s := by
  rw [← Bridge.omegaToY_some,matchesOne]
  cases omegaToY s with
  | none => simp
  | some v => rw [one_eq,Option.some.injEq]

/-- All four results, including rejection at and above the endpoint.
Acceptance exactly characterizes the stated rank and generation facts. -/
theorem accept_iff (c : Claim) : accept c = true ↔ Accurate c := by
  cases c with
  | normalize s w b =>
    simp only [accept,Accurate,Bool.and_eq_true,word_iff,flag_iff b (Scale.isStandardFast_iff s),
      and_assoc]
  | fromOne s y w b =>
    simp only [accept,Accurate,Bool.and_eq_true,flag_iff b (one_fixed s),one_iff,
      Scale.isStandardFast_iff,matchesOne_iff,and_assoc]
    constructor
    · rintro ⟨g,e,f,h,_,d⟩
      exact ⟨g,e,f,h,d.symm.trans e⟩
    rintro ⟨g,e,f,h,d⟩
    exact ⟨g,e,f,h,g,e.trans d.symm⟩
  | fromOmega s w y b =>
    simp only [accept,Accurate,Bool.and_eq_true,word_iff,flag_iff b (Scale.isStandardFast_iff s),
      matchesOne_iff,and_assoc]
  | outside s =>
    simp only [accept,Accurate,← Bridge.accepted_iff_y]
    cases Bridge.accepted s <;> decide

theorem outside_iff (s : Expr) :
    accept (.outside s) = true ↔ rank (seed 2) ≤ rank s := by
  rw [accept_iff,Accurate,Bridge.exact_interval,not_lt]

end OmegaY.Normalization.Review

#print axioms OmegaY.Normalization.Review.accept_iff
#print axioms OmegaY.Normalization.Review.outside_iff
