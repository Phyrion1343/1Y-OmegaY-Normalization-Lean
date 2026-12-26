import cli.Claim
import Lean.Data.Json

/-! # Parsing a browser export and checking all entries -/
namespace Y1Check
open OneY.Normalization OneY.Numeric OneY.Normalization.Machine
open ZeroY (Expr)
open Lean (Json)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def space (ch : Char) : Char :=
  let u := ch.toNat
  if 9 ≤ u ∧ u ≤ 13 ∨ u = 160 ∨ u = 5760 ∨ 8192 ≤ u ∧ u ≤ 8202 ∨
      u = 8232 ∨ u = 8233 ∨ u = 8239 ∨ u = 8287 ∨ u = 12288 ∨ u = 65279
    then ' ' else ch

def render (xs : List Nat) : String :=
  if xs.isEmpty then "∅" else String.intercalate "," (xs.map toString)

def trim (s : String) : String := s.trimAscii.toString

def parse (raw : String) : Except String Expr := do
  let s := trim (raw.map space)
  if s == "∅" then return Expr.empty
  if s.isEmpty then throw "Empty input. Use ∅ for the empty expression."
  let s := if (s.startsWith "[" && s.endsWith "]") || (s.startsWith "(" && s.endsWith ")")
    then trim ((s.drop 1).dropEnd 1).toString else s
  if s.isEmpty then return Expr.empty
  let mut xs := #[]
  for piece in (s.replace "，" ",").splitOn "," do
    let digits := (piece.splitOn " ").filter (fun t => !t.isEmpty)
    if digits.isEmpty then throw "Missing digit between commas."
    for component in digits do
      let some v := component.toNat? | throw s!"Invalid digit {component}"
      xs := xs.push v
  let vs := xs.toList
  if h : (∀ v ∈ vs, 0 < v) ∧ (vs = [] ∨ vs.head? = some 1) then
    return ⟨vs,h⟩
  throw "A nonempty expression must start with 1 and contain only positive integers."

def entries (z : Json) : Except String (Array Entry) := do
  let mut rows := #[]
  for x in ← (← z.getObjVal? "history").getArr? do
    if (← (← x.getObjVal? "step").getNat?) != rows.size+1 then throw "Bad step number."
    let before ← (← x.getObjVal? "before").getNat?
    let after ← (← x.getObjVal? "after").getNat?
    let g ← parse (← (← x.getObjVal? "result").getStr?)
    rows := rows.push (⟨before,after,g.values⟩ : Entry)
  return rows

def fieldNat (j : Json) (k : String) : Except String Nat := do
  (← j.getObjVal? k).getNat?

def fieldDigits (j : Json) (k : String) : Except String Nat := do
  let some n := (← (← j.getObjVal? k).getStr?).toNat? | throw s!"Invalid natural number in {k}."
  return n

def parseRoute (p : Json) : Except String Route.Path := do
  let seed ← parse (← (← p.getObjVal? "seed").getStr?)
  let [1,k] := seed.values | throw "Invalid seed."
  if k < 2 then throw "Seed must be (1,n) with n at least 2."
  let deletions ← fieldNat p "deletions"
  let mut rounds := #[]
  for j in ← (← p.getObjVal? "rounds").getArr? do
    let r : Route.Round :=
      ⟨← fieldNat j "column", ← fieldNat j "root", ← fieldNat j "copies",
       ← fieldNat j "take", ← fieldNat j "trim", ← fieldDigits j "from",
       ← fieldDigits j "to", ← fieldDigits j "lowerings"⟩
    rounds := rounds.push r
  return ⟨k-1,deletions,rounds.toList⟩

def parsePair (j : Json) : Except String Route.Pair := do
  let x ← parse (← (← j.getObjVal? "first").getStr?)
  let y ← parse (← (← j.getObjVal? "second").getStr?)
  return ⟨← fieldNat j "offset", ← fieldNat j "ones", ← (← j.getObjVal? "flipped").getBool?,
    ← fieldNat j "period", x.values, y.values⟩

def evidence (s t : Expr) (z : Json) : Except String (Option Route.Pair) := do
  let .ok j := z.getObjVal? "equality" | return none
  match ← (← j.getObjVal? "kind").getStr? with
  | "identical" =>
    if s.values != t.values then throw "The two expressions are not identical."
    return none
  | "shift" => return some (← parsePair j)
  | "budget" | "open" => return none
  | _ => throw "Unknown comparison method."

def readClaim (item : Json) : Except String Claim := do
  let s ← parse (← (← item.getObjVal? "word").getStr?)
  let z ← item.getObjVal? "z"
  let src ← (← z.getObjVal? "input").getStr?
  if src != render s.values then throw "Saved input does not agree with the original text."
  let out ← (← z.getObjVal? "output").getStr?
  let t ← parse out
  if out != render t.values then throw "Output is not in canonical decimal notation."
  let std ← (← z.getObjVal? "standard").getBool?
  let rows ← entries z
  let p ← parseRoute (← z.getObjVal? "path")
  return ⟨s,t,std,← fieldNat z "length",← fieldNat z "steps",← fieldNat z "peak",
    rows,p,← evidence s t z⟩

structure Bundle where
  base : Bool
  cap : Nat
  items : List Json

def readBundle (data : String) : Except String Bundle := do
  let root ← Json.parse data
  if (← (← root.getObjVal? "format").getStr?) != "1-Y-normalization-v1" then
    throw "Unrecognized record format."
  let base ← (← (← root.getObjVal? "settings").getObjVal? "base").getBool?
  let trace ← fieldNat (← root.getObjVal? "settings") "trace"
  let items ← (← root.getObjVal? "items").getArr?
  if items.isEmpty then throw "No entries."
  return ⟨base,trace,items.toList⟩

def inspectItem (core single : Bool) (b : Bundle) (j : Json) : Except String Unit :=
  match readClaim j with
  | .error msg => .error msg
  | .ok c => c.check core b.base single b.cap

def checkItems (core single : Bool) (b : Bundle) : Nat → List Json → Except String Nat
  | n, [] => .ok n
  | n, j::js =>
    match inspectItem core single b j with
    | .ok _ => checkItems core single b (n+1) js
    | .error msg => .error s!"Entry {n+1} is incomplete or incorrect. {msg}"

def record (core : Bool) (data : String) : Except String Nat :=
  match readBundle data with
  | .error msg => .error msg
  | .ok b => checkItems core (b.items.length == 1) b 0 b.items

theorem item_sound {core single : Bool} {b : Bundle} {j : Json}
    (ok : inspectItem core single b j = .ok ()) :
    ∃ c : Claim, readClaim j = .ok c ∧ c.Correct b.base := by
  unfold inspectItem at ok
  split at ok
  · contradiction
  rename_i c h
  exact ⟨c,h,Claim.sound ok⟩

theorem items_sound {core single : Bool} {b : Bundle} {n k : Nat} {xs : List Json}
    (ok : checkItems core single b n xs = .ok k) :
    k = n + xs.length ∧ ∀ j ∈ xs, ∃ c : Claim, readClaim j = .ok c ∧ c.Correct b.base := by
  induction xs generalizing n with
  | nil =>
    rw [checkItems] at ok
    exact ⟨(Except.ok.inj ok).symm, by simp⟩
  | cons j js ih =>
    rw [checkItems] at ok
    split at ok
    · rename_i a h
      obtain ⟨w,g⟩ := ih ok
      refine ⟨by rw [List.length_cons];omega,?_⟩
      intro y f
      rcases List.mem_cons.mp f with rfl|q
      · exact item_sound h
      exact g y q
    contradiction

/-- Accepted data have the claimed number of parsed entries. Each parsed
entry has the unique same-rank generated output, a genuine route and a
correct prefix of the rank-preserving trace. -/
theorem record_sound {core : Bool} {data : String} {n : Nat} (ok : record core data = .ok n) :
    ∃ b : Bundle, readBundle data = .ok b ∧ n = b.items.length ∧
      ∀ j ∈ b.items, ∃ c : Claim, readClaim j = .ok c ∧ c.Correct b.base := by
  unfold record at ok
  split at ok
  · contradiction
  rename_i b h
  obtain ⟨w,v⟩ := items_sound ok
  exact ⟨b,h,by simpa using w,v⟩

end Y1Check
