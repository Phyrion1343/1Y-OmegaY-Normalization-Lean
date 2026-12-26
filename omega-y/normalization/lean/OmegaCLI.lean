import OmegaReview

/-!
Command-line access to total normalization, the two translators and the native and table-based standardness checks and JSON result review.
The argument list may be empty. A literal ∅ also denotes the empty word.
-/
namespace OmegaY.Normalization.Bridge
open Expansion Dynamics

def parseWord (args : List String) : Option (List Nat) := do
  if args = [] || args = ["∅"] then return []
  let words := args.flatMap fun s => (s.replace "，" ",").splitOn ","
  words.mapM (fun x => x.trimAscii.toString.toNat?)

def run (mode : String) (x : Expr) : IO UInt32 := do
  match mode with
  | "normalize" => IO.println (Scale.normalizeFast x).val
  | "core" => IO.println (Scale.withBudget x 0).val
  | "unit" => IO.println (Scale.normalize x).val
  | "scan" => IO.println (Scale.isStandardFast x)
  | "y" => IO.println (encode (read x)).val.val
  | "omega" => match omegaToY x with
    | some s => IO.println s.values
    | none => IO.println "Outside the 1-Y interval."
  | "low" =>
    if accepted x then IO.println (normalizeLow x).val
    else
      IO.eprintln "This command requires a mountain strictly below ω²."
      return 2
  | "standard" => IO.println (standard x.val)
  | _ =>
    IO.eprintln "Choose normalize, core, unit, standard, scan, y, omega, low, batch, compare, or review."
    return 2
  return 0

/-- Stream one JSON triple per legal word. An invalid row fails the batch. -/
def batch (compareVersions : Bool) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut n := 0
  repeat
    let s ← stdin.getLine
    if s.isEmpty then break
    n := n+1
    let s := s.trimAscii.toString
    if s.isEmpty then continue
    if let some w := parseWord [s] then
      match legal w with
      | .isTrue h =>
        let x : Expr := ⟨w,h⟩
        let out := (Scale.normalizeFast x).val
        let ok := Scale.isStandardFast x
        if compareVersions then
          if out != (Scale.withBudget x 0).val || out != (Scale.normalize x).val ||
              ok != Scale.isStandard x then
            IO.eprintln s!"Algorithm disagreement at line {n}."
            return 1
        stdout.putStrLn s!"[{w},{ok},{out}]"
        stdout.flush
        continue
      | .isFalse _ => pure ()
    IO.eprintln s!"Invalid word at line {n}."
    return 2
  return 0

def dispatch (args : List String) : IO UInt32 := do
  if let "review" :: files := args then return ← Review.reviewFiles files
  if args == ["batch"] then return ← batch false
  if args == ["compare"] then return ← batch true
  let mode::args := args | do
    IO.eprintln "Expected a mode and an optional comma-separated word."
    return 2
  if let some w := parseWord args then
    match legal w with
    | .isTrue h => return ← run mode ⟨w,h⟩
    | .isFalse _ => pure ()
  IO.eprintln "Expected the empty word or a finite list of positive integers starting with 1."
  return 2
end OmegaY.Normalization.Bridge

def main (args : List String) : IO UInt32 := OmegaY.Normalization.Bridge.dispatch args
