import cli.CheckPath
import Tail
import AppendOne

/-! # Small independent certificates for the two matching expansions

When this check succeeds, no normalization run needs to be trusted to
deduce equality of the two ordinal ranks. The certificate may reverse
the inputs and remove a common finite string of terminal ones.
-/
namespace OneY.Normalization.Route
open Numeric Machine
open ZeroY (Expr)
set_option autoImplicit false

structure Pair where
  offset : Nat
  ones : Nat
  flipped : Bool
  period : Nat
  first : List Nat
  second : List Nat

def Pair.check (p : Pair) (s t : Expr) : Bool :=
  if p.ones ≤ length s ∧ p.ones ≤ length t then
    let x := s.take (length s - p.ones)
    let y := t.take (length t - p.ones)
    if 0 < p.period ∧ length x = length y + p.offset * p.period ∧
        p.first.length = length x - 1 + p.period ∧
        p.second.length = p.first.length + p.period ∧
        x.values ≠ [] ∧ y.values ≠ [] ∧
        x.values ++ List.replicate p.ones 1 = s.values ∧
        y.values ++ List.replicate p.ones 1 = t.values then
      expandFast x 1 == p.first && expandFast y (1+p.offset) == p.first &&
      expandFast x 2 == p.second && expandFast y (2+p.offset) == p.second
    else false
  else false

def Pair.verify (p : Pair) (s t : Expr) : Bool :=
  if p.flipped then p.check t s else p.check s t

theorem Pair.check_rank {p : Pair} {s t : Expr} (e : p.check s t = true) :
    rank s = rank t := by
  unfold check at e
  split at e
  · dsimp only at e
    split at e
    · rename_i h
      obtain ⟨_,_,_,_,nx,ny,sx,ty⟩ := h
      simp only [Bool.and_eq_true,beq_iff_eq,expandFast_eq] at e
      obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := e
      have u := rank_of_two nx ny p.offset (Expr.ext (a.trans b.symm)) (Expr.ext (c.trans d.symm))
      have f := (rank_withOnes_iff _ _ p.ones).mpr u
      have xs : withOnes (s.take (length s-p.ones)) p.ones = s :=
        Expr.ext ((withOnes_values _ _).trans sx)
      have yt : withOnes (t.take (length t-p.ones)) p.ones = t :=
        Expr.ext ((withOnes_values _ _).trans ty)
      rwa [xs,yt] at f
    contradiction
  contradiction

theorem Pair.verify_rank {p : Pair} {s t : Expr} (e : p.verify s t = true) :
    rank s = rank t := by
  unfold verify at e
  split at e
  · exact (Pair.check_rank e).symm
  exact Pair.check_rank e

/-- An accepted route and a pair of matching expansions certify the complete
normalization claim independently of the normalization algorithm. -/
theorem certified_by_pair {p : Pair} {q : Path} {s t : Expr}
    (h : verify q t = true) (e : p.verify s t = true) :
    IsNormalForm s t ∧ normalizeLarge s = t := by
  have f : IsNormalForm s t := ⟨generated_of_verify h,(Pair.verify_rank e).symm⟩
  exact ⟨f,(normalizeLarge_iff s t).mpr f⟩

end OneY.Normalization.Route
