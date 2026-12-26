import cli.Rounds

/-! # Every accepted generation record is a genuine 1-Y expansion path -/
namespace OneY.Normalization.Route
open Numeric
open ZeroY (Expr)
set_option autoImplicit false

structure Path where
  height : Nat
  deletions : Nat
  rounds : List Round

def Path.start (p : Path) : Expr := (Expr.seed p.height).take (2-p.deletions)

def verify (p : Path) (t : Expr) : Bool :=
  if 0 < p.height ∧ p.deletions ≤ 2 then
    match run (length t) p.start p.rounds with
    | some u => u.values == t.values
    | none => false
  else false

theorem verify_sound {p : Path} {t : Expr} (h : verify p t = true) :
    0 < p.height ∧ p.deletions ≤ 2 ∧ ExpansionPath (Expr.seed p.height) t := by
  unfold verify at h
  split at h
  · rename_i c
    split at h
    · rename_i u f
      have e : u = t := Expr.ext (beq_iff_eq.mp h)
      have q := run_ok f
      rw [e] at q
      exact ⟨c.1,c.2,(path_take (Expr.seed p.height) (2-p.deletions)).trans q⟩
    contradiction
  contradiction

theorem generated_of_verify {p : Path} {t : Expr} (h : verify p t = true) :
    Generated t := ⟨p.height,(verify_sound h).2.2⟩

end OneY.Normalization.Route
