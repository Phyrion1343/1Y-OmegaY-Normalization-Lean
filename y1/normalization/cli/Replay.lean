import cli.Pair
import cli.Complete

/-! # Recomputing the numerical answer and the saved history -/
namespace Y1Check
open OneY.Normalization OneY.Numeric OneY.Normalization.Machine
open ZeroY (Expr)
set_option autoImplicit false

def compute (core : Bool) (s : Expr) : Expr :=
  if core then basic.large s 0 else normalizeLarge s

theorem compute_eq (core : Bool) (s : Expr) : compute core s = normalForm s := by
  unfold compute
  split
  · rw [Driver.large_eq,Driver.result_eq]
  rw [normalizeLarge_eq,normalize_eq]

def matchesValues (core : Bool) (s : Expr) (xs : List Nat) : Bool :=
  (compute core s).values == xs

/-- The numeric test accepts precisely the unique correct answer. -/
theorem matchesValues_iff (core : Bool) (s : Expr) (xs : List Nat) :
    matchesValues core s xs = true ↔
      ∃ t : Expr, t.values = xs ∧ Generated t ∧ rank t = rank s := by
  rw [matchesValues,compute_eq,beq_iff_eq]
  constructor
  · exact fun h => ⟨_,h,spec s⟩
  rintro ⟨t,h,g⟩
  rwa [(normalForm_eq_iff s t).mpr g]

structure Entry where
  before : Nat
  after : Nat
  digits : List Nat

structure Report where
  digits : List Nat
  steps : Nat
  peak : Nat
  mismatch : Option Nat

def inspect (entries : Array Entry) (n before : Nat) (s : State)
    (bad : Option Nat) : Option Nat :=
  if bad.isSome then bad else
    match entries[n]? with
    | none => none
    | some row =>
      if row.before == before && row.after == s.raw.n &&
         row.digits == decodeFast s.raw.cols s.raw.n then none else some (n+1)

/-- Replay by the same certified single-step function. Only the prefix of
the history saved by the page is decoded. The final word is always decoded. -/
def replay (d : Driver) (entries : Array Entry) (s : State) (n peak : Nat)
    (bad : Option Nat) : Report :=
  match h : d.tick s with
  | none => ⟨decodeFast s.raw.cols s.raw.n,n,peak,bad⟩
  | some _ =>
    let s' := d.advance s h
    let bad' := inspect entries n s.raw.n s' bad
    replay d entries s' (n+1) (max peak s'.raw.n) bad'
termination_by s
decreasing_by exact d.decreases s h

theorem replay_eq (d : Driver) (entries : Array Entry) (s : State) (n peak : Nat)
    (bad : Option Nat) : (replay d entries s n peak bad).digits =
      decodeFast (d.run s).cols (d.run s).n := by
  induction s using states_wf.induction generalizing n peak bad with
  | h s ih =>
    rw [replay,Driver.run]
    split
    · rename_i e
      split
      · rfl
      rename_i _ f
      cases e.symm.trans f
    rename_i _ e
    split
    · rename_i f
      cases e.symm.trans f
    rename_i _ f
    obtain rfl := Option.some.inj (f.symm.trans e)
    exact ih _ (d.decreases s e) _ _ _

def report (base : Bool) (s : Expr) (entries : Array Entry) : Report :=
  let k := if base then 0 else 2048 + 64 * length s
  replay accelerated entries (startFast s k) 0 (length s) none

/-- Neither the saved history nor the choice of strategy can change
the numeric result against which the browser answer is checked. -/
theorem report_eq (base : Bool) (s : Expr) (entries : Array Entry) :
    (report base s entries).digits = (normalForm s).values := by
  unfold report
  dsimp only
  rw [replay_eq]
  exact (Driver.fastDigits_eq _ _ _).trans (Driver.digits_ok _ _ _)

theorem report_correct (base : Bool) (s t : Expr) (entries : Array Entry) :
    (report base s entries).digits = t.values ↔ Generated t ∧ rank t = rank s := by
  change _ ↔ IsNormalForm s t
  rw [report_eq,← normalForm_eq_iff]
  exact ⟨Expr.ext,fun h => congrArg Expr.values h⟩

end Y1Check
