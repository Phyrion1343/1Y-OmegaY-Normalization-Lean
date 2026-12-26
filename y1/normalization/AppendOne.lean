import Rank

/-! # The rank of a word ending in one -/
namespace OneY.Normalization
open OneY.Numeric
open ZeroY (Expr)
set_option autoImplicit false

def appendOne (s : Expr) : Expr :=
  ⟨s.values ++ [1], by
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact s.legal.1 x h
      · simp at h
        omega
    · right
      rcases s.legal.2 with e | e
      · simp [e]
      · simp [List.head?_append,e]⟩

theorem expand_appendOne (s : Expr) (n : Nat) :
    expand (appendOne s) n = s := by
  have h : (appendOne s).values.length-1 = s.values.length := by simp [appendOne]
  have e : (ofSequence (appendOne s).values).forest.parent ((appendOne s).values.length-1) =
      none := by
    apply Row.parent_none_of_one
    rw [h]
    change (s.values ++ [1])[s.values.length]?.getD 1 = 1
    simp
  apply Expr.ext
  change expandValues _ _ _ = _
  rw [expandValues_of_no_parent _ _ _ e, h]
  simp [appendOne]

theorem rank_appendOne (s : Expr) :
    rank (appendOne s) = Order.succ (rank s) := by
  apply le_antisymm
  · apply rank_le_of_children
    intro u h
    obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp h
    rw [expand_appendOne]
    exact Order.lt_succ _
  · apply Order.succ_le_of_lt
    apply step_lt
    exact step_iff_nonempty.mpr ⟨by simp [appendOne],0,expand_appendOne s 0⟩

def withOnes (s : Expr) (n : Nat) : Expr := (appendOne^[n]) s

theorem withOnes_values (s : Expr) (n : Nat) :
    (withOnes s n).values = s.values ++ List.replicate n 1 := by
  induction n with
  | zero => simp [withOnes]
  | succ n ih =>
    have e : withOnes s (n+1) = appendOne (withOnes s n) :=
      Function.iterate_succ_apply' appendOne n s
    rw [e]
    change (withOnes s n).values ++ [1] = _
    rw [ih, List.append_assoc, List.replicate_succ']

theorem rank_withOnes_iff (s t : Expr) (n : Nat) :
    rank (withOnes s n) = rank (withOnes t n) ↔ rank s = rank t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e (u : Expr) : withOnes u (n+1) = appendOne (withOnes u n) :=
      Function.iterate_succ_apply' appendOne n u
    rw [e, e, rank_appendOne, rank_appendOne, ← ih]
    constructor
    · intro h
      apply le_antisymm
      · apply Order.lt_succ_iff.mp
        rw [← h]
        exact Order.lt_succ _
      · apply Order.lt_succ_iff.mp
        rw [h]
        exact Order.lt_succ _
    · exact congrArg Order.succ

end OneY.Normalization
#print axioms OneY.Normalization.rank_withOnes_iff
