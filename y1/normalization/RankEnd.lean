import AppendOne
import ConcatRank
import FromAbove

/-! # Zeros, successors, and limit ordinals in the lifted system -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000

open RootIndexed RootGeometry

variable {s t : Expr} {z : RootAddress}

theorem rank_pos_of_nonempty (n : s.values ≠ []) : 0 < rank s :=
  lt_of_le_of_lt bot_le (step_lt (step_iff_nonempty.mpr ⟨n,0,rfl⟩))

theorem rank_zero_iff (s : Expr) : rank s = 0 ↔ s.values = [] :=
  ⟨fun e => by_contra fun n => (rank_pos_of_nonempty n).ne' e,rank_empty⟩

/-- For a nontrivial last column the entire fundamental sequence
is strictly increasing in rank, also for nonstandard input. -/
theorem Bad.strict_mono (h : Bad s z) : StrictMono (fun n => rank (expand s n)) := by
  intro a b l
  apply rank_strict_of_path (expand_reaches_earlier s l.le)
  intro e
  have w := congrArg length e
  rw [h.size,h.size] at w
  exact (border_strict h.left l).ne w

theorem Bad.limit (h : Bad s z) : Order.IsSuccLimit (rank s) := by
  have u : s.values ≠ [] := List.length_pos_iff.mp h.nonempty
  rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨(rank_pos_of_nonempty u).ne',?_⟩
  intro a ha
  obtain ⟨_,p,l⟩ := lt_iff_step.mp ha
  obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp p
  have v := lt_of_le_of_lt l (h.strict_mono (Nat.lt_succ_self n))
  exact lt_of_le_of_lt (Order.succ_le_of_lt v)
    (step_lt (step_iff_nonempty.mpr ⟨u,n+1,rfl⟩))

theorem empty_one_or_bad (s : Expr) :
    s.values = [] ∨ (∃ t, s = appendOne t) ∨ ∃ z, Bad s z := by
  by_cases h : s.values = []
  · exact .inl h
  have n : 0 < length s := List.length_pos_iff.mpr h
  right
  cases e : findBadRoot s.values s.legal (length s-1) with
  | none =>
    exact .inl ⟨s.take (length s-1),Expr.ext (last_blank (by omega) (blank_of_none e))⟩
  | some z => exact .inr ⟨z,e⟩

theorem rank_limit_iff (s : Expr) :
    Order.IsSuccLimit (rank s) ↔ ∃ z, Bad s z := by
  refine ⟨fun l => ?_,fun ⟨_,h⟩ => h.limit⟩
  rcases empty_one_or_bad s with e|⟨t,rfl⟩|h
  · exact (l.ne_zero (rank_empty e)).elim
  · exact (l.succ_ne _ (rank_appendOne t).symm).elim
  exact h

theorem rank_succ_iff (s : Expr) (a : Ordinal.{0}) :
    rank s = Order.succ a ↔ ∃ t, s = appendOne t ∧ rank t = a := by
  constructor
  · intro e
    rcases empty_one_or_bad s with h|⟨t,rfl⟩|⟨z,h⟩
    · have v := Order.lt_succ a
      rw [← e,rank_empty h] at v
      exact (not_lt_of_ge bot_le v).elim
    · rw [rank_appendOne] at e
      exact ⟨t,rfl,Order.succ_injective e⟩
    exact (h.limit.succ_ne a e.symm).elim
  rintro ⟨t,rfl,rfl⟩
  exact rank_appendOne _

end OneY.Normalization
