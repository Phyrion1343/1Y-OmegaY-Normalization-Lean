import LowStep

/-!
# Verified 1-Y ↔ ω-Y conversion

The executable forward and inverse maps have no extra correctness
hypotheses. On arbitrary inputs in dimension one, the round trip is
itself an executable numerical ω-Y normalizer. The bound [1,4] is
strict and applies to the standard form.
-/
namespace OmegaY.Normalization.Bridge

open Expansion Expansion.Dynamics
open OneY.Normalization.Machine (normalizeLarge)
set_option autoImplicit false

theorem common (x : Initial) : Shared x.val := Low.low_shared _ (small x)

theorem low_rank (s : Expr) (k : KeyDimension s 1) :
    ry (read s) = rank s := shared_rank s (Low.low_shared s k)

theorem low_iso (s : Expr) (k : KeyDimension s 1) :
    Nonempty (OneY.Normalization.properLt (read s) ≃r properLt s) :=
  (proper_iso _ _).mp (low_rank s k)

theorem checked (s : ZeroY.Expr) (x : Expr) :
    check s x = true ↔ x = (toOmega s).val := exact_check common s x

theorem bounded (s : ZeroY.Expr) (bits columns : Nat) {t : List Nat}
    (ok : convert s bits columns = some t) : t = (toOmega s).val.val :=
  convert_sound common _ _ _ ok

def encode (s : ZeroY.Expr) : Initial :=
  ⟨⟨inverse common s,by rw [inverse_spec]; exact (toOmega s).val.property⟩,by
    have h : (⟨inverse common s,by rw [inverse_spec]; exact (toOmega s).val.property⟩ : Expr)
        = (toOmega s).val := Subtype.ext (inverse_spec common s)
    exact h.symm ▸ (toOmega s).property⟩

def decode (x : Initial) : Y := ⟨back x.val,(OneY.Normalization.normalization _).1⟩

theorem encode_eq (s : ZeroY.Expr) : encode s = toOmega s :=
  Subtype.ext (Subtype.ext (inverse_spec common s))

theorem decode_eq (x : Initial) : decode x = toOne x := Subtype.ext (shared_back x (common x))

theorem encode_rank (s : ZeroY.Expr) : rank (encode s).val = ry s := by
  rw [encode_eq,toOmega_spec]

theorem decode_rank (x : Initial) : ry (decode x).val = rank x.val := by
  rw [decode_eq,toOne_spec]

theorem encode_iso (s : ZeroY.Expr) :
    Nonempty (OneY.Normalization.properLt s ≃r properLt (encode s).val) :=
  (proper_iso _ _).mp (encode_rank _).symm

theorem decode_iso (x : Initial) :
    Nonempty (OneY.Normalization.properLt (decode x).val ≃r properLt x.val) :=
  (proper_iso _ _).mp (decode_rank _)

theorem round_trip_y (s : ZeroY.Expr) : (decode (encode s)).val = normalizeLarge s := by
  rw [decode_eq,encode_eq,round_arbitrary]

theorem round_trip_omega (x : Initial) : encode (decode x).val = x := by
  rw [encode_eq,decode_eq,round_omega]

def translator : ltY ≃r ltO where
  toFun s := encode s.val
  invFun := decode
  left_inv s := by change decode (encode s.val) = s; rw [decode_eq,encode_eq,round_one]
  right_inv := round_trip_omega
  map_rel_iff' := by
    intro s t
    change ltO (encode s.val) (encode t.val) ↔ _
    rw [encode_eq,encode_eq,monotone]

def normalizeLow (s : Expr) := (encode (read s)).val

theorem normalizeLow_eq (s : Expr) (k : KeyDimension s 1) :
    normalizeLow s = normal s := by
  rw [normalizeLow,encode_eq]
  exact (shared_normal s (Low.low_shared s k)).symm

theorem normalizeLow_spec (s : Expr) (k : KeyDimension s 1) :
    Generated (normalizeLow s) ∧ rank (normalizeLow s) = rank s ∧
      ∀ t, Generated t → rank t = rank s → t = normalizeLow s := by
  rw [normalizeLow_eq s k]
  exact spec s

theorem normalized_cut (s : Expr) :
    (∃ t : ZeroY.Expr, ry t = rank s) ↔ Dynamics.Lex (normal s) (seed 2) := by
  rw [exact_interval,← lt_iff,(fixed (seed 2)).mpr (PTO.root 2).property]

end OmegaY.Normalization.Bridge

#print axioms OmegaY.Normalization.Low.same_step
#print axioms OmegaY.Normalization.Bridge.checked
#print axioms OmegaY.Normalization.Bridge.bounded
#print axioms OmegaY.Normalization.Bridge.translator
#print axioms OmegaY.Normalization.Bridge.round_trip_y
#print axioms OmegaY.Normalization.Bridge.round_trip_omega
#print axioms OmegaY.Normalization.Bridge.encode_iso
#print axioms OmegaY.Normalization.Bridge.decode_iso
#print axioms OmegaY.Normalization.Bridge.normalizeLow_spec
#print axioms OmegaY.Normalization.Bridge.normalized_cut
