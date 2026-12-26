import AlgoRun
import AlgoFold
import AlgoLater

/-! # Executable normalization with both accelerators and all-input correctness -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}
variable {R U : Sheet} {protect : Bool}

open Numeric
open ZeroY (Expr ExprLt)

def accelerate (R : Sheet) (m t : Nat) : Sheet :=
  match contract R with
  | some U => U
  | none => fastChange R m t

def fastPass (R : Sheet) : Option Sheet :=
  (locate R.cols R.n).map fun z => accelerate R z.1 z.2

theorem fast_ok (u : Records A R) (o : Ordered A) :
    match fastPass R with
    | none => Regular A
    | some S => ∃ B, Edit A B ∧ Records B S := by
  unfold fastPass
  rcases h : locate R.cols R.n with _|⟨m,t⟩
  · exact (stop_iff u o).mp h
  change ∃ B, Edit A B ∧ Records B (accelerate R m t)
  unfold accelerate
  cases f : contract R with
  | some T => exact contract_ok u o f
  | none => exact fastChange_ok u o h

def accelerated : Driver := ⟨fastPass,fun r o => fast_ok r o⟩

/-- The finite shortcut budget of the standalone page. -/
def normalize (s : Expr) : Expr := accelerated.result s (2048 + 64 * length s)

/-- Correctness for all legal finite 1-Y expressions, with no bound
on entries, extraction levels, intermediate widths or step count. -/
theorem normalize_eq (s : Expr) : normalize s = normalForm s :=
  accelerated.result_eq s _

theorem normalize_spec (s : Expr) : IsNormalForm s (normalize s) :=
  (normalForm_eq_iff _ _).mp (normalize_eq s).symm

theorem normalize_generated (s : Expr) : Generated (normalize s) := (normalize_spec s).1

theorem normalize_rank (s : Expr) : rank (normalize s) = rank s := (normalize_spec s).2

theorem normalize_unique (s t : Expr) :
    normalize s = t ↔ Generated t ∧ rank t = rank s := by
  rw [normalize_eq];exact normalForm_eq_iff s t

theorem shortcut_independent (s : Expr) (n : Nat) :
    accelerated.result s n = coreNormalize s :=
  (accelerated.result_eq s n).trans (basic.result_eq s 0).symm

theorem normalize_idempotent (s : Expr) : normalize (normalize s) = normalize s := by
  simp only [normalize_eq,idempotent]

theorem normalize_fixed (s : Expr) : normalize s = s ↔ Generated s := by
  rw [normalize_eq,fixed_iff]

theorem normalize_equal (s t : Expr) : normalize s = normalize t ↔ rank s = rank t := by
  rw [normalize_eq,normalize_eq,same_iff]

theorem normalize_lt (s t : Expr) : ExprLt (normalize s) (normalize t) ↔ rank s < rank t := by
  rw [normalize_eq,normalize_eq,less_iff]

#print axioms normalize_spec
#print axioms normalize_unique
#print axioms shortcut_independent
#print axioms normalize_equal
#print axioms normalize_lt

end OneY.Normalization.Machine
