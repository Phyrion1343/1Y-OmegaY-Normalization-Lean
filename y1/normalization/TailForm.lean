import RankEnd

/-! # Standardization preserves the entire final run of ones -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {s t : Expr}

theorem strip_standard (h : Generated (appendOne s)) : Generated s :=
  path_generated h (by
    have a := ExpansionPath.single (appendOne s) 0
    rwa [expand_appendOne] at a)

theorem normalization_appendOne (s : Expr) :
    normalizeLarge (appendOne s) = appendOne (normalizeLarge s) := by
  obtain ⟨a,b,_⟩ := normalization (appendOne s)
  rw [rank_appendOne] at b
  obtain ⟨t,h,r⟩ := (rank_succ_iff _ _).mp b
  rw [h] at a
  exact h.trans (congrArg appendOne ((Machine.normalizeLarge_iff s t).mpr
    ⟨strip_standard a,r⟩).symm)

theorem standard_appendOne_iff (s : Expr) :
    Generated (appendOne s) ↔ Generated s := by
  refine ⟨strip_standard,fun g => (normalization_fixed _).mp ?_⟩
  rw [normalization_appendOne,(normalization_fixed s).mpr g]

theorem normalization_withOnes (s : Expr) (n : Nat) :
    normalizeLarge (withOnes s n) = withOnes (normalizeLarge s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e (t : Expr) : withOnes t (n+1) = appendOne (withOnes t n) :=
      Function.iterate_succ_apply' appendOne n t
    rw [e,e,normalization_appendOne,ih]

/-- The number of trailing ones is preserved exactly, even if the
total length changes. State this for each possible suffix length. -/
theorem has_ones_iff (s : Expr) (n : Nat) :
    (∃ t, normalizeLarge s = withOnes t n) ↔ ∃ t, s = withOnes t n := by
  refine ⟨?_,by rintro ⟨t,rfl⟩;exact ⟨_,normalization_withOnes t n⟩⟩
  induction n generalizing s with
  | zero => intro; exact ⟨s,rfl⟩
  | succ n ih =>
    have e (t : Expr) : withOnes t (n+1) = appendOne (withOnes t n) :=
      Function.iterate_succ_apply' appendOne n t
    rintro ⟨t,h⟩
    rw [e] at h
    have u : rank s = Order.succ (rank (withOnes t n)) := by
      rw [← (normalization s).2.1,h,rank_appendOne]
    obtain ⟨a,rfl,_⟩ := (rank_succ_iff _ _).mp u
    rw [normalization_appendOne] at h
    have d : normalizeLarge a = withOnes t n :=
      Expr.ext (List.append_cancel_right (congrArg Expr.values h))
    obtain ⟨v,b⟩ := ih a ⟨t,d⟩
    exact ⟨v,by rw [e,b]⟩

end OneY.Normalization
