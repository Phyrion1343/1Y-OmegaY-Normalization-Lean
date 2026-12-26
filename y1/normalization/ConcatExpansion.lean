import PrefixTiles

/-! # Concatenation commutes with expanding a nonempty suffix -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000

open RootIndexed RootGeometry
variable {s t v : Expr} {d n : Nat} {z w : RootAddress}

theorem independent_bad (a : Ins (code t) (code v) 0 d)
    (p : Bad t z) (q : Bad v w) (n : Nat) :
    Ins (code (expand t n)) (code (expand v n)) 0 d := by
  have width : length v = length t+d := a.width
  have left := p.left
  have end' : length v-1 = length t-1+d := by omega
  obtain ⟨e,b⟩ := a.prefix_tiles p.peak (p.tiles n) q.peak (q.tiles n) end'
  rw [← p.size,← q.size] at e
  rw [← p.size] at b
  have hv : 0 < length v := by omega
  have y := (concat_expansion_step v hv n).same (x:=length v-1) (by rw [code_n];omega)
  refine ⟨Nat.zero_le _,e,?_,a.prefix_free (code_ordered _) (y.restrict (by omega))⟩
  intro k r i j hj
  rw [code_n] at hj
  have g : push 0 d j < length (expand v n) := by
    rw [push_right _ (Nat.zero_le _),e];omega
  exact (expanded_same v n g).trans
    ((b.image (Nat.lt_succ_of_lt hj)).trans (expanded_same t n hj).symm)

theorem independent_expansion (a : Ins (code t) (code v) 0 d)
    (ht : 0 < length t) (n : Nat) :
    Ins (code (expand t n)) (code (expand v n)) 0 d := by
  have width : length v = length t+d := a.width
  have e : length v-1 = length t-1+d := by omega
  cases p : findBadRoot t.values t.legal (length t-1) with
  | none =>
    have u := blank_of_none p
    have x := blank_step (by rw [code_n];omega) u (concat_expansion_step t ht n)
    have y := blank_step (by rw [code_n];omega) (a.blank (Nat.zero_le _) u)
      (concat_expansion_step v (by omega) n)
    rw [x,y]
    exact a.trim (Nat.zero_le _) (by rw [code_n];omega)
  | some z =>
    have l : Bad t z := p
    cases q : findBadRoot v.values v.legal (length v-1) with
    | some w => exact independent_bad a l q n
    | none =>
      have b := blank_of_none q
      rw [e] at b
      exact (b (a.peak (Nat.zero_le _) l.peak).bit).elim

/-- Identical copy count, including zero, at every extraction depth. -/
theorem expand_concat (s t : Expr) (ht : 0 < length t) (n : Nat) :
    expand (concat s t) n = concat s (expand t n) := by
  have v : 0 < length (concat s t) := by rw [concat_len];omega
  refine of_independent (independent_expansion (concat_code s t) ht n) ?_
  have a := (concat_expansion_step (concat s t) v n).start
    (show length s < (code (concat s t)).n by rw [code_n,concat_len];omega)
  exact a.2.trans (concat_same _ _)

end OneY.Normalization
