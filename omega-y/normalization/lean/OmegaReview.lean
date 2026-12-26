import ScaleReview
import Lean.Data.Json

/-!
Read the two offline tools' exported JSON files without invoking the tools themselves.
Only parse mathematical claims, never executable code. Presentation, intermediate
history, timing, and cached status fields are not trusted as proof.
-/
namespace OmegaY.Normalization.Review
open Expansion Dynamics
open Lean (Json)
set_option autoImplicit false

private def textAt (obj : Json) (field : String) : Except String String := do
  (← obj.getObjVal? field).getStr?

private def wordAt (obj : Json) (field : String) : Except String Expr := do
  let str ← textAt obj field
  let some xs := if str == "∅" then some [] else (str.splitOn ",").mapM String.toNat? |
    throw s!"invalid word in '{field}'"
  unless xs.isEmpty || String.intercalate "," (xs.map toString) == str do
    throw s!"noncanonical digits in '{field}'"
  match Bridge.legal xs with
  | .isTrue h => return ⟨xs,h⟩
  | .isFalse _ => throw s!"illegal word in '{field}'"

private def missing (obj : Json) (k : String) := (obj.getObjValD k).isNull

private def same (obj : Json) (a b : String) : Except String Unit := do
  unless (← textAt obj a) == (← textAt obj b) do
    throw s!"'{a}' disagrees with '{b}'"

private def readNorm (r : Json) : Except String Claim := do
  unless missing r "error" && missing r "outside" do
    throw "a failed calculation is not a normalization"
  let s ← wordAt r "input"
  let w ← wordAt r "output"
  let b ← (← r.getObjVal? "standard").getBool?
  unless missing r "comparison" do
    let c ← r.getObjVal? "comparison"
    match ← textAt c "status" with
    | "same" =>
      unless (← textAt c "output") == (← textAt r "output") do
        throw "the comparison output differs from the primary result"
    | "incomplete" =>
      unless missing c "output" do throw "unexpected incomplete comparison result"
    | _ => throw "unknown comparison status"
  return .normalize s w b

private def readBridge (mode : String) (r : Json) : Except String Claim := do
  unless mode == (← textAt r "from") do throw "inconsistent source direction"
  let s ← wordAt r "input"
  unless missing r "outside" do
    unless (← (← r.getObjVal? "outside").getBool?) && mode == "ω-Y" &&
        missing r "error" && missing r "output" && missing r "one" && missing r "omega" &&
        missing r "sourceForm" && missing r "standard" && missing r "rankImage" do
      throw "invalid out-of-range record"
    return .outside s
  unless missing r "error" do throw "a failed calculation is not a translation"
  let w ← wordAt r "omega"
  let y := Bridge.read (← wordAt r "one")
  let b ← (← r.getObjVal? "standard").getBool?
  let forward := mode == "1-Y"
  unless (← textAt r "to") == (if forward then "ω-Y" else "1-Y") do
    throw "inconsistent target direction"
  same r "output" (if forward then "omega" else "one")
  same r "sourceForm" (if forward then "one" else "omega")
  same r "rankImage" "one"
  if forward then return .fromOne (Bridge.read s) y w b
  return .fromOmega s w y b

def readClaims (file : String) : Except String (Array Claim) := do
  let j ← Lean.Json.parse file
  unless (← textAt j "rule") == "weak magma" do throw "unexpected expansion rule"
  let reader ← match ← textAt j "format" with
    | "omega-Y-normalization-v1" => pure readNorm
    | "1Y-omegaY-conversion-v1" => do
      let mode ← textAt j "mode"
      unless mode == "1-Y" || mode == "ω-Y" do throw "invalid direction"
      pure (readBridge mode)
    | _ => throw "unknown export format"
  let rows ← (← j.getObjVal? "records").getArr?
  if rows.isEmpty then throw "no mathematical claim to check"
  let mut cs := #[]
  for r in rows do
    match reader r with
    | .error e => throw s!"row {cs.size+1}: {e}"
    | .ok c => cs := cs.push c
  return cs

private def describe : Claim → String
  | .normalize s w _ => s!"omega {s.val} -> {w.val}"
  | .fromOne s y w _ => s!"one {s.values} -> {y.values} = omega {w.val}"
  | .fromOmega s w y _ => s!"omega {s.val} -> {w.val} = one {y.values}"
  | .outside s => s!"omega {s.val} is outside the interval"

def reviewFiles (paths : List String) : IO UInt32 := do
  if paths.isEmpty then
    IO.eprintln "Expected at least one JSON file after review."
    return 2
  let mut bad := false
  let mut good := 0
  for file in paths do
    IO.println s!"Checking {file}"
    let data ← try IO.FS.readFile file catch e =>
      IO.eprintln s!"Cannot read the file: {e}"
      bad := true
      continue
    match readClaims data with
    | .error e =>
      IO.eprintln s!"Invalid export: {e}"
      bad := true
    | .ok claims =>
      let mut i := 0
      for c in claims do
        i := i+1
        if accept c then
          IO.println s!"OK row {i}: {describe c}"
          good := good+1
        else
          IO.eprintln s!"REJECT row {i}: {describe c}"
          bad := true
  if bad then return 1
  IO.println s!"All {good} mathematical claims accepted."
  return 0

end OmegaY.Normalization.Review
