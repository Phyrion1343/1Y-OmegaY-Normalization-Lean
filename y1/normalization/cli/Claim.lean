import cli.StepRank

/-! # Soundness for a parsed normalization record -/
namespace Y1Check
open OneY.Normalization OneY.Numeric OneY.Normalization.Machine OneY.Normalization.Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Claim where
  input : Expr
  output : Expr
  standard : Bool
  width : Nat
  steps : Nat
  peak : Nat
  rows : Array Entry
  path : Route.Path
  pair : Option Route.Pair

namespace Claim

def shiftOK (c : Claim) : Bool :=
  match c.pair with
  | some p => p.verify c.input c.output
  | none => true

def check (core base single : Bool) (cap : Nat) (c : Claim) : Except String Unit :=
  let r := report base c.input c.rows
  if r.digits ≠ c.output.values then .error s!"Incorrect output. Expected {r.digits}."
  else if r.mismatch ≠ none then .error s!"Incorrect intermediate expression at step {r.mismatch.getD 0}."
  else if ¬(c.rows.size ≤ r.steps ∧ c.steps = r.steps) then
    .error s!"Incorrect step count. Expected {r.steps}."
  else if ¬((single = true ∨ c.rows.size ≠ 0) → c.rows.size = min cap r.steps) then
    .error "The saved history is incomplete."
  else if c.peak ≠ r.peak then .error s!"Incorrect maximum width. Expected {r.peak}."
  else if core && !base && !(matchesValues true c.input c.output.values) then
    .error "The unaccelerated run gave a different output."
  else if c.standard ≠ (c.input.values == c.output.values) then .error "Inconsistent standard-form status."
  else if c.width ≠ length c.output then .error "Inconsistent output length."
  else if Route.verify c.path c.output ≠ true then .error "Incorrect generation path."
  else if c.shiftOK ≠ true then .error "Incorrect two-expansion certificate."
  else .ok ()

structure Correct (base : Bool) (c : Claim) : Prop where
  normal : IsNormalForm c.input c.output
  unique : ∀ t : Expr, IsNormalForm c.input t → t = c.output
  computed : normalizeLarge c.input = c.output
  status : c.standard = true ↔ Generated c.input
  width : c.width = length c.output
  seed : 0 < c.path.height
  path : ExpansionPath (Expr.seed c.path.height) c.output
  steps : c.steps = (logOf base c.input).length
  peak : c.peak = widest (logOf base c.input) (length c.input)
  saved : c.rows.toList = (logOf base c.input).take c.rows.size
  preserve : ∀ row ∈ c.rows.toList, SameRank c.input row
  shift : ∀ p, c.pair = some p → p.verify c.input c.output = true

private theorem pass (p : Prop) [Decidable p] (msg : String) (tail : Except String Unit) :
    ((if p then Except.error msg else tail) = .ok ()) ↔ ¬p ∧ tail = .ok () := by
  by_cases h : p <;> simp [h]

theorem sound {core base single : Bool} {cap : Nat} {c : Claim}
    (ok : check core base single cap c = .ok ()) : Correct base c := by
  simp only [check,pass,ne_eq,not_not] at ok
  obtain ⟨d,no,⟨size,count⟩,_,peak,_,status,width,path,shift,_⟩ := ok
  have spec : IsNormalForm c.input c.output := (report_correct _ _ _ _).mp d
  have v := (normalizeLarge_iff _ _).mpr spec
  have h := report_history base c.input c.rows
  have r := Route.verify_sound path
  refine ⟨spec,fun t ht => ((normalizeLarge_iff _ _).mpr ht).symm.trans v,v,?_,width,r.1,r.2.2,
    count.trans h.1,peak.trans h.2.1,h.2.2 no size,saved_rank no size,?_⟩
  · rw [status,beq_iff_eq,← normalization_fixed,v]
    exact ⟨fun e => Expr.ext e.symm,fun e => congrArg Expr.values e.symm⟩
  · intro p hp
    rwa [shiftOK,hp] at shift

end Claim
end Y1Check
