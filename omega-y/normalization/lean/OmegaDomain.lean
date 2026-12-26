import TallEvent

/-!
# Exact executable domain test

All legal inputs, including nonstandard ones, are classified by the
physical diagram alone. We do not normalize ω-Y before testing it.
-/
namespace OmegaY.Normalization.Bridge
open Canonical Expansion
open Expansion.Dynamics (Expr diagram diagram_build KeyDimension seed)
open Geometry Geometry.Frame
open OneY.Normalization.Machine (normalizeLarge normalizeLarge_equal)
set_option autoImplicit false

def native (x : Expr) : Mountain :=
  match build x.val with
  | .ok m => m
  | .error _ => #[]

theorem native_eq (x : Expr) : native x = diagram x := by
  rw [native,diagram_build]

def inBand (F : Frame) : Bool :=
  decide (∀ c : Fin F.width, ∀ i : Fin (F.length c),
    ∀ d ∈ (F.cells c i).row.coeffs.support, d ≤ 1)

def accepted (x : Expr) : Bool := inBand (Frame.ofMountain (native x))

theorem accepted_iff (x : Expr) : accepted x = true ↔ KeyDimension x 1 := by
  rw [accepted,native_eq,inBand,decide_eq_true_eq]
  constructor
  · intro h u d l
    by_contra g
    exact l.not_ge (h u.1 u.2 d (Finsupp.mem_support_iff.mpr g))
  intro h c i d e
  exact le_of_not_gt fun l => (Finsupp.mem_support_iff.mp e) (h ⟨c,i⟩ d l)

theorem accepted_iff_small (x : Expr) : accepted x = true ↔ Dynamics.Lex (normal x) (seed 2) :=
  (accepted_iff x).trans (Low.cut_iff x)

theorem accepted_iff_y (x : Expr) :
    accepted x = true ↔ ∃ s : ZeroY.Expr, ry s = rank x :=
  (accepted_iff x).trans (Low.rank_iff x)

def omegaToY (x : Expr) : Option ZeroY.Expr :=
  if accepted x then some (back x) else none

theorem omegaToY_none (x : Expr) :
    omegaToY x = none ↔ ¬ ∃ s : ZeroY.Expr, ry s = rank x := by
  simp [omegaToY,← accepted_iff_y]

theorem omegaToY_some (x : Expr) (s : ZeroY.Expr) :
    omegaToY x = some s ↔ OneY.Numeric.Generated s ∧ ry s = rank x := by
  constructor
  · intro h
    unfold omegaToY at h
    split at h
    next u =>
      obtain rfl := Option.some.inj h
      have g := OneY.Normalization.normalization (read x)
      exact ⟨g.1,g.2.1.trans (low_rank x ((accepted_iff x).mp u))⟩
    contradiction
  rintro ⟨g,r⟩
  have e := (accepted_iff_y x).mpr ⟨_,r⟩
  rw [omegaToY,if_pos e]
  exact congrArg some ((OneY.Normalization.normalization (read x)).2.2 s g
    (r.trans (low_rank x ((accepted_iff x).mp e)).symm)).symm

theorem omega_round (x : Expr) {s : ZeroY.Expr} (ok : omegaToY x = some s) :
    (encode s).val = normal x := by
  have h := ((in_interval _).mp (encode s).property).1
  exact ((normal_iff _ _).mpr ⟨h,(encode_rank s).trans ((omegaToY_some _ _).mp ok).2⟩).symm

theorem y_round (s : ZeroY.Expr) :
    omegaToY (encode s).val = some (normalizeLarge s) := by
  obtain ⟨a,b,_⟩ := OneY.Normalization.normalization s
  exact (omegaToY_some _ _).mpr ⟨a,b.trans (encode_rank s).symm⟩

end OmegaY.Normalization.Bridge

#print axioms OmegaY.Normalization.Bridge.accepted_iff_y
#print axioms OmegaY.Normalization.Bridge.accepted_iff_small
#print axioms OmegaY.Normalization.Bridge.omegaToY_none
#print axioms OmegaY.Normalization.Bridge.omegaToY_some
#print axioms OmegaY.Normalization.Bridge.omega_round
#print axioms OmegaY.Normalization.Bridge.y_round
