import AlgoFastCodec
import AlgoNormalize

/-! # An executable normalizer with polynomial profiles and binary search -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000


open Numeric
open ZeroY (Expr ExprLt)

def inputFast (e : Expr) : Sheet :=
  let raw := buildFast e (length e)
  ⟨length e,(freeze raw.1 (length e)).get⟩

theorem inputFast_eq (e : Expr) : inputFast e = input e := by
  rw [inputFast,buildFast_eq e le_rfl]
  rfl

def startFast (e : Expr) (n : Nat) : State :=
  ⟨n,inputFast e,by rw [inputFast_eq];exact (initial e n).valid⟩

theorem startFast_eq (e : Expr) (n : Nat) : startFast e n = initial e n := by
  simp only [startFast,initial,inputFast_eq]

def Driver.fastDigits (d : Driver) (e : Expr) (n : Nat) : List Nat :=
  let out := d.run (startFast e n)
  decodeFast out.cols out.n

theorem Driver.fastDigits_eq (d : Driver) (e : Expr) (n : Nat) :
    d.fastDigits e n = d.digits e n := by
  simp only [fastDigits,startFast_eq,decodeFast_eq,digits]

def Driver.large (d : Driver) (e : Expr) (n : Nat) : Expr :=
  ⟨d.fastDigits e n,by rw [d.fastDigits_eq,d.digits_ok];exact (normalForm e).legal⟩

theorem Driver.large_eq (d : Driver) (e : Expr) (n : Nat) : d.large e n = d.result e n :=
  Expr.ext (d.fastDigits_eq e n)

def normalizeLarge (e : Expr) : Expr := accelerated.large e (2048 + 64 * length e)

theorem normalizeLarge_eq (e : Expr) : normalizeLarge e = normalize e :=
  accelerated.large_eq e _

theorem normalizeLarge_spec (e : Expr) : IsNormalForm e (normalizeLarge e) := by
  rw [normalizeLarge_eq]; exact normalize_spec e

theorem normalizeLarge_iff (e t : Expr) :
    normalizeLarge e = t ↔ Generated t ∧ rank t = rank e := by
  rw [normalizeLarge_eq,normalize_unique]

theorem normalizeLarge_equal (e t : Expr) :
    normalizeLarge e = normalizeLarge t ↔ rank e = rank t := by
  rw [normalizeLarge_eq,normalizeLarge_eq,normalize_equal]

theorem normalizeLarge_lt (e t : Expr) :
    ExprLt (normalizeLarge e) (normalizeLarge t) ↔ rank e < rank t := by
  rw [normalizeLarge_eq,normalizeLarge_eq,normalize_lt]

#print axioms normalizeLarge_eq
#print axioms normalizeLarge_spec
#print axioms normalizeLarge_iff
#print axioms normalizeLarge_equal
#print axioms normalizeLarge_lt

end OneY.Normalization.Machine
