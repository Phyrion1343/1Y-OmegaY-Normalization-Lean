import cli.Preview

/-! # Replay the compressed copy, trim, and decrement rounds of a route -/
namespace OneY.Normalization.Route
open Numeric RootIndexed Machine
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s t u : Expr} {v : Snapshot} {n b a limit : Nat}

/-- An active expansion prefix expressed in the original syntax. -/
theorem digits_eq (e : snapshot s n b = some v) :
    v.digits = ((expand s n).take b).values := by
  rw [← show (expand s n).values.take b = ((expand s n).take b).values from rfl,
    ← expandPrefix_eq,expandPrefix,e]

def word (s : Expr) (n b : Nat) (v : Snapshot) (e : snapshot s n b = some v) : Expr :=
  ⟨v.digits,by rw [digits_eq e];exact ((expand s n).take b).legal⟩

theorem word_eq (e : snapshot s n b = some v) :
    word s n b v e = (expand s n).take b := Expr.ext (digits_eq e)

theorem root_width (e : snapshot s n b = some v) :
    (∃ z, Bad s z ∧ v.root = z.column) ∧ v.width = length (expand s n) := by
  rw [snapshot_eq] at e
  cases h : findBadRoot s.values s.legal (length s-1) with
  | none => rw [h] at e;cases e
  | some z =>
    rw [h,Option.map_some] at e
    obtain rfl := Option.some.inj e
    exact ⟨⟨z,h,rfl⟩,rfl⟩

/-- One batch of decrements, carried out in one numeric update. -/
def dropTo (s : Expr) (a : Nat) : Option Expr :=
  if h : 0 < length s - 1 ∧ 0 < a ∧ a ≤ digit s (length s-1) then
    some (ended s (length s-1) a h.1 (by change length s-1 < length s;omega) h.2.1)
  else none

theorem dropTo_ok (e : dropTo s a = some u) : ExpansionPath s u := by
  unfold dropTo at e
  split at e
  · rename_i h
    obtain rfl := Option.some.inj e
    let j := length s-1
    have l : j < s.values.length := by change length s-1 < length s; omega
    have eq : ended s j (digit s j) h.1 l (digit_pos s j) = s := by
      apply Expr.ext
      change s.values.take j ++ [digit s j] = s.values
      rw [digit,List.getElem?_eq_getElem l,Option.getD_some,← List.take_succ_eq_append_getElem l,
        show j+1 = s.values.length by change length s-1+1 = length s;omega,List.take_length]
    have p := lower_ended s j h.1 l a (digit s j) h.2.1 h.2.2
    rwa [eq] at p
  contradiction

/-- Column numbers in exported routes are one-based. -/
structure Round where
  column : Nat
  root : Nat
  copies : Nat
  kept : Nat
  trim : Nat
  start : Nat
  finish : Nat
  lowerings : Nat

def step (limit : Nat) (s : Expr) (r : Round) : Option Expr :=
  if r.kept ≤ limit ∧ r.column = length s then
    match e : snapshot s r.copies r.kept with
    | none => none
    | some v =>
      if v.root + 1 = r.root ∧ v.width = r.kept + r.trim ∧
          v.digits.getLast? = some r.start ∧ r.start = r.finish + r.lowerings then
        dropTo (word s r.copies r.kept v e) r.finish
      else none
  else none

theorem step_ok {r : Round} (e : step limit s r = some u) : ExpansionPath s u := by
  unfold step at e
  split at e
  · split at e
    · contradiction
    rename_i v h
    split at e
    · have p := dropTo_ok e
      rw [word_eq h] at p
      exact ((ExpansionPath.single s r.copies).trans
        (path_take (expand s r.copies) r.kept)).trans p
    contradiction
  contradiction

def run (limit : Nat) (s : Expr) : List Round → Option Expr
  | [] => some s
  | r::rs => (step limit s r).bind (fun t => run limit t rs)

theorem run_ok {rs : List Round} (e : run limit s rs = some t) : ExpansionPath s t := by
  induction rs generalizing s with
  | nil =>
    change some s = some t at e
    exact Option.some.inj e ▸ ExpansionPath.refl s
  | cons r rs ih =>
    rw [run] at e
    cases h : step limit s r with
    | none => rw [h] at e;contradiction
    | some u =>
      rw [h] at e
      change run limit u rs = some t at e
      exact (step_ok h).trans (ih e)

end OneY.Normalization.Route
