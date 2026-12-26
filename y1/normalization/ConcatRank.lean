import ConcatExpansion

/-! # Exact ordinal addition, before and after 1-Y normalization -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {s t u v : Expr}

theorem concat_assoc (s t u : Expr) : concat (concat s t) u = concat s (concat t u) :=
  Expr.ext (List.append_assoc ..)

theorem rank_empty (h : t.values = []) : rank t = 0 := by
  apply le_antisymm _ bot_le
  exact rank_le_of_children fun _ g => ((step_iff_nonempty.mp g).1 h).elim

theorem step_concat (s : Expr) (h : Step u t) : Step (concat s u) (concat s t) := by
  obtain ⟨a,n,rfl⟩ := step_iff_nonempty.mp h
  have ht : 0 < length t := List.length_pos_iff.mpr a
  have l : 0 < length (concat s t) := by rw [concat_len];omega
  exact step_iff_nonempty.mpr ⟨List.length_pos_iff.mp l,n,expand_concat _ _ ht _⟩

/-- The right operand may be any legal word. The sum is ordinal addition. -/
theorem rank_concat (s t : Expr) : rank (concat s t) = rank s + rank t := by
  induction t using wf.induction with
  | h t ih =>
    by_cases ht : t.values = []
    · have a : concat s t = s := Expr.ext (by simp [concat,ht])
      rw [a,rank_empty ht,add_zero]
    apply le_antisymm
    · apply rank_le_of_children
      intro u h
      obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp h
      have a : Step (expand t n) t := step_iff_nonempty.mpr ⟨ht,n,rfl⟩
      rw [expand_concat _ _ (List.length_pos_iff.mpr ht),ih _ a,add_lt_add_iff_left]
      exact step_lt a
    have v : rank s ≤ rank (concat s t) := by
      have a := path_le (path_take (concat s t) (length s))
      rwa [concat_left] at a
    apply (Ordinal.le_sub_of_le v).mp
    apply rank_le_of_children
    intro u h
    rw [Ordinal.lt_sub,← ih u h]
    exact step_lt (step_concat s h)

/-- Either operand may be replaced by any equal-rank word. -/
theorem normalization_congr (a : normalizeLarge s = normalizeLarge u)
    (b : normalizeLarge t = normalizeLarge v) :
    normalizeLarge (concat s t) = normalizeLarge (concat u v) := by
  apply (Machine.normalizeLarge_equal _ _).mpr
  rw [rank_concat,rank_concat,(Machine.normalizeLarge_equal _ _).mp a,
    (Machine.normalizeLarge_equal _ _).mp b]

theorem normalization_concat (s t : Expr) :
    normalizeLarge (concat (normalizeLarge s) (normalizeLarge t)) =
    normalizeLarge (concat s t) :=
  normalization_congr (normalization_idempotent s) (normalization_idempotent t)

theorem normalization_cancel_left (s t u : Expr) :
    normalizeLarge (concat s t) = normalizeLarge (concat s u) ↔
    normalizeLarge t = normalizeLarge u := by
  rw [Machine.normalizeLarge_equal,Machine.normalizeLarge_equal,rank_concat,rank_concat,
    add_right_inj]

theorem normalization_compare_right (s t u : Expr) :
    ExprLt (normalizeLarge (concat s t)) (normalizeLarge (concat s u)) ↔
    ExprLt (normalizeLarge t) (normalizeLarge u) := by
  rw [Machine.normalizeLarge_lt,Machine.normalizeLarge_lt,rank_concat,rank_concat,
    add_lt_add_iff_left]

end OneY.Normalization
