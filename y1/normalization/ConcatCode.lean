import Independence

/-! # Concatenating legal words inserts an independent prefix -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {s t u : Expr} {m n i j d : Nat}

theorem concat_free (s t : Expr) : Free (code (concat s t)) 0 (length s) := by
  intro k q i j _ hi hj b
  rw [Nat.zero_add] at hi hj
  have h : 0 < length s := by omega
  have w := Table.bound b
  rw [code_n,concat_len] at w
  have f : 0 < t.values.length := by change 0 < length t;omega
  have a : (concat s t).take (length s+1) = snoc s h 0 := by
    apply Expr.ext
    change (s.values ++ t.values).take (s.values.length+1) = s.values ++ [1]
    rw [List.take_append,List.take_of_length_le (Nat.le_succ _),Nat.add_sub_cancel_left,first_one t f]
  have r : Same (code (snoc s h 0)) (code (concat s t)) (length s+1) := by
    rw [←a,code_take];exact take_same _ _
  have u := ((code_ordered _).interval (touch b) hi hj).change r (Nat.lt_succ_self _)
  obtain ⟨_,_,e⟩ := u
  exact (snoc_blank h) e

theorem concat_code (s t : Expr) : Ins (code t) (code (concat s t)) 0 (length s) := by
  obtain ⟨A,a⟩ := (concat_free s t).omit (by rw [code_n,concat_len];omega)
  obtain ⟨v,rfl⟩ := (a.ordered (code_ordered _)).represent
  have w := independent_digits a
  change s.values ++ t.values = (s.values ++ t.values).take s.values.length ++ v.values at w
  rw [List.take_append_length,List.append_cancel_left_eq] at w
  have e : t = v := Expr.ext w
  subst v
  exact a

theorem of_independent {v : Expr} (a : Ins (code t) (code v) 0 (length s))
    (h : Same (code v) (code s) (length s)) : v = concat s t := by
  have x : (code v).take (length s) = code s :=
    take_eq h (by rw [a.width];omega) rfl
  have p : v.take (length s) = s := code_injective (by rw [code_take];exact x)
  have y : v.values.take (length s) = s.values := congrArg Expr.values p
  apply Expr.ext
  change v.values = s.values ++ t.values
  exact (independent_digits a).trans (by rw [y])

end OneY.Normalization
