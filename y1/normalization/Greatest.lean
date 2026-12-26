import Y1Normalization

/-! # The standard form is the lexicographically greatest word of its rank -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {s t : Expr} {i : Nat}

theorem equal_prefix_of_same (h : Same (code t) (code s) i)
    (a : i ≤ length s) (b : i ≤ length t) : s.take i = t.take i := by
  apply code_injective
  rw [code_take,code_take]
  exact ((take_same _ _).trans (h.symm.trans (take_same _ _).symm)).eq
    (Nat.min_eq_left a) (Nat.min_eq_left b)

theorem exprLt_of_short (old : Same (code t) (code s) i)
    (adv : Short (code s) i (code t) i i) : ExprLt s t := by
  obtain ⟨z,k,q,ls,hit,_⟩ := (show Short (code s) i (code t) i i from adv)
  have x := adv
  have b : i < length t := Table.bound hit
  by_cases a : i < length s
  · have p : 0 < i := by omega
    have v := equal_prefix_of_same old a.le b.le
    have y : Short (code (s.take (i+1))) i (code (t.take (i+1))) i i := by
      rw [code_take,code_take]
      exact ((take_same (code s) _).symm.short x).change_right (take_same _ _)
    have c : length (s.take i) = i := length_take s _ a.le
    have d : 0 < length (s.take i) := by omega
    let m := s.values[i]-1
    let n := t.values[i]-1
    have l : s.take (i+1) = snoc (s.take i) d m := by
      apply Expr.ext
      change s.values.take (i+1) = s.values.take i ++ [s.values[i]-1+1]
      rw [List.take_succ_eq_append_getElem a,Nat.sub_add_cancel (s.legal.1 _ (List.getElem_mem a))]
    have r : t.take (i+1) = snoc (s.take i) d n := by
      apply Expr.ext
      change t.values.take (i+1) = (s.take i).values ++ [t.values[i]-1+1]
      rw [v,List.take_succ_eq_append_getElem b,Nat.sub_add_cancel (t.legal.1 _ (List.getElem_mem b))]
      rfl
    rw [l,r] at y
    have lt : m < n := (snoc_iff d).mp (by rwa [c])
    have first : Matches s t i := by
      intro j hj
      have f := congrArg (fun u : Expr => u.values[j]?) v
      change (s.values.take i)[j]? = (t.values.take i)[j]? at f
      rwa [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj] at f
    apply first.lt a b
    rw [digit,digit,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b]
    simp only [Option.getD_some]
    unfold m n at lt
    omega
  have e := equal_prefix_of_same (old.restrict (Nat.le_of_not_lt a)) (Nat.le_refl _)
    (by omega)
  have u : s.take (length s) = s := Expr.ext List.take_length
  rw [u] at e
  rcases ZeroY.exprLt_trichotomy s t with rfl | g | g
  · omega
  · exact g
  exact (path_not_lt (path_take t (length s)) (by rwa [← e])).elim

theorem Table.Change.lex (h : Change (code s) (code t) i) : ExprLt s t :=
  exprLt_of_short h.old h.advance

theorem Table.Edits.advances {A B : Table} (e : Edits A B) : A = B ∨ ∃ i, Change A B i := by
  induction e with
  | refl => exact .inl rfl
  | tail _ step ih =>
    obtain ⟨j,h⟩ := step.change
    right
    rcases ih with rfl|⟨i,g⟩
    · exact ⟨j,h⟩
    exact g.join h

theorem normalization_ge (s : Expr) : s = normalizeLarge s ∨ ExprLt s (normalizeLarge s) := by
  rw [Machine.normalizeLarge_eq,Machine.normalize_eq]
  rcases (core_normalizes s).edits.advances with h|⟨_,h⟩
  · exact .inl (code_injective h)
  exact .inr h.lex

theorem normalization_greatest {s t : Expr} (e : rank t = rank s) :
    t = normalizeLarge s ∨ ExprLt t (normalizeLarge s) := by
  rw [← (Machine.normalizeLarge_equal t s).mpr e]
  exact normalization_ge t

theorem standard_iff_maximal (s : Expr) :
    Generated s ↔ ∀ t : Expr, rank t = rank s → ¬ ExprLt s t := by
  constructor
  · intro g t e h
    have b := normalization_greatest e
    rw [(normalization_fixed s).mpr g] at b
    rcases b with rfl|b
    · exact ZeroY.exprLt_irrefl _ h
    exact SeqLt.asymm h b
  intro h
  have z := h _ (normalization s).2.1
  exact (normalization_fixed s).mp ((normalization_ge s).resolve_right z).symm

end OneY.Normalization
