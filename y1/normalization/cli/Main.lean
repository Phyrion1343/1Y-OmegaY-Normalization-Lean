import cli.Record

/-! # Run the proved normalizer, export a witness, or verify a saved record
The proof about the return value of `record` is in `cli.Record`.
File access and console rendering are ordinary IO.
-/
namespace Y1Check
open OneY.Normalization OneY.Numeric OneY.Normalization.Machine
open ZeroY (Expr)
open Lean (Json)
set_option autoImplicit false

def roundData (r : Route.Round) : Json :=
  Json.mkObj [("column",Lean.toJson r.column),("root",Lean.toJson r.root),
    ("copies",Lean.toJson r.copies),("take",Lean.toJson r.kept),("trim",Lean.toJson r.trim),
    ("from",.str (toString r.start)),("to",.str (toString r.finish)),
    ("lowerings",.str (toString r.lowerings))]

def routeData (p : Route.Path) : Json :=
  Json.mkObj [("seed",.str (render (Expr.seed p.height).values)),
    ("deletions",Lean.toJson p.deletions),("rounds",.arr (p.rounds.map roundData).toArray)]

/-- Produce a compact, replayable record using only the certified Lean functions. -/
def exportRoute (base : Bool) (s : Expr) : Json :=
  let r := report base s #[]
  let t : Expr := ⟨r.digits,by
    unfold r
    rw [report_eq]
    exact (normalForm s).legal⟩
  let src := Json.str (render s.values)
  let z := Json.mkObj [("input",src),("output",.str (render t.values)),
    ("standard",Lean.toJson (s.values == t.values)),("length",Lean.toJson (length t)),
    ("steps",Lean.toJson r.steps),("peak",Lean.toJson r.peak),("history",.arr #[]),
    ("path",routeData (Route.witness t))]
  let cfg := Json.mkObj [("base",Lean.toJson base),("trace",Lean.toJson (0 : Nat))]
  Json.mkObj [("format",.str "1-Y-normalization-v1"),("settings",cfg),
    ("items",.arr #[Json.mkObj [("word",src),("z",z)]])]

def fail (reason : String) : IO UInt32 := do
  IO.eprintln reason
  return 1

def run (core : Bool) (args : List String) : IO UInt32 := do
  match args with
  | ["--route",raw] =>
    match parse raw with
    | .error e => fail e
    | .ok s => IO.println (exportRoute core s).pretty; return 0
  | ["--prefix",copies,count,raw] =>
    let some n := copies.toNat? | return ← fail "The copy count must be a natural number."
    let some b := count.toNat? | return ← fail "The prefix length must be a natural number."
    match parse raw with
    | .error e => fail e
    | .ok s => IO.println (render (expandPrefix s n b)); return 0
  | ["--record",path] =>
    match record core (← IO.FS.readFile path) with
    | .error e => fail e
    | .ok n => IO.println s!"OK. Lean recomputed {n} results and verified their generation paths."; return 0
  | _ =>
    let lines ← match args with
      | ["--batch",path] => pure ((← IO.FS.readFile path).splitOn "\n")
      | [] => pure ((← (← IO.getStdin).readToEnd).splitOn "\n")
      | xs => pure xs
    let mut count := 0
    for line in lines do
      if !(trim (line.map space)).isEmpty then
        count := count + 1
        match parse line with
        | .error e => return ← fail s!"Entry {count}. {e}"
        | .ok s => IO.println (render (compute core s).values)
    if count = 0 then return ← fail "No entries. Use ∅ for the empty expression."
    return 0

end Y1Check

def main (args : List String) : IO UInt32 :=
  match args with
  | "--core" :: xs => Y1Check.run true xs
  | xs => Y1Check.run false xs
