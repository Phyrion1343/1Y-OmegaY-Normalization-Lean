import Greatest

/-! # Exactly the standard words are reachable from every larger legal word -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {s t : Expr}

theorem path_of_comes (a : Comes (code s) (code t)) : ExpansionPath t s := by
  have aux {B : Table} (d : Desc B (code t)) : ∃ v, ExpansionPath t v ∧ B = code v := by
    clear a
    generalize h : code t = C at d
    induction d generalizing t with
    | single e =>
      rw [← h] at e
      obtain ⟨v,u,rfl⟩ := table_step e
      exact ⟨v,path_of_step u,rfl⟩
    | tail _ e ih =>
      rw [← h] at e
      obtain ⟨v,u,rfl⟩ := table_step e
      obtain ⟨w,p,c⟩ := ih (t:=v) rfl
      exact ⟨w,(path_of_step u).trans p,c⟩
  rcases a with e|e
  · rw [code_injective e]; exact .refl _
  obtain ⟨v,p,c⟩ := aux e
  rwa [code_injective c]

/-- The upper word does not need to be generated. The lower word may be empty. -/
theorem reaches_standard_iff (gs : Generated s) :
    ExpansionPath t s ↔ ¬ ExprLt t s := by
  refine ⟨path_not_lt,fun l => ?_⟩
  rcases first_difference (code s) (code t) (length s) with a|⟨j,hj,c,u⟩
  · rcases Nat.le_total (length s) (length t) with h|h
    · have eq : t.take (length s) = s := code_injective (by
        rw [code_take]; exact take_eq a.symm h rfl)
      rw [← eq]
      exact path_take _ _
    have eq : s.take (length t) = t := code_injective (by
      rw [code_take];exact take_eq (a.restrict h) h rfl)
    have r : ExpansionPath s t := eq ▸ path_take s (length t)
    rcases ZeroY.exprLt_trichotomy t s with e|e|e
    · rw [e];exact .refl _
    · exact (l e).elim
    exact (path_not_lt r e).elim
  rcases u with u|u
  case inr => exact (l (exprLt_of_short c u)).elim
  have v := u
  obtain ⟨i,k,q,b,hit,_⟩ := u
  have ht := Table.bound hit
  obtain ⟨G,K,r,y,p⟩ := (code_ordered s).rise (by omega : 0 < j) hj
  have reach := ((return_iff _).mpr gs).reached (code_ordered s) p
  have c' := (take_same (code t) (j+1)).restrict (Nat.le_succ _)
  have a := p.below (c'.trans c.symm) (v.change_right (take_same _ _))
    ((code_ordered t).trim _) (Nat.min_eq_left ht)
  have z := reach.trans a
  rw [← code_take] at z
  exact (path_take t _).trans (path_of_comes z)

theorem rank_strict_of_path (p : ExpansionPath t s) (ne : s ≠ t) : rank s < rank t :=
  descent_lt (p.eq_or_strictDescent.resolve_left ne)

theorem standard_lt_rank (gs : Generated s) (l : ExprLt s t) : rank s < rank t := by
  refine rank_strict_of_path ((reaches_standard_iff gs).mpr (SeqLt.asymm l)) ?_
  rintro rfl
  exact ZeroY.exprLt_irrefl _ l

theorem normalization_upper (s t : Expr) (le : rank t ≤ rank s) :
    t = normalizeLarge s ∨ ExprLt t (normalizeLarge s) := by
  rcases ZeroY.exprLt_trichotomy t (normalizeLarge s) with e|a|b
  · exact .inl e
  · exact .inr a
  have h := standard_lt_rank (normalization s).1 b
  rw [(normalization s).2.1] at h
  exact (not_lt_of_ge le h).elim

theorem standard_iff_greatest (s : Expr) :
    Generated s ↔ ∀ t : Expr, rank t ≤ rank s → ¬ ExprLt s t := by
  constructor
  · exact fun gs _ l e => not_lt_of_ge l (standard_lt_rank gs e)
  intro a
  exact (standard_iff_maximal s).mpr fun t e => a t e.le

theorem standard_iff_reachable_from_above (s : Expr) :
    Generated s ↔ ∀ t : Expr, ExprLt s t → ExpansionPath t s := by
  constructor
  · exact fun gs _ l => (reaches_standard_iff gs).mpr (SeqLt.asymm l)
  intro a
  apply (standard_iff_maximal s).mpr
  intro t e l
  have h := rank_strict_of_path (a t l) (by rintro rfl;exact ZeroY.exprLt_irrefl _ l)
  exact h.ne e.symm

end OneY.Normalization
