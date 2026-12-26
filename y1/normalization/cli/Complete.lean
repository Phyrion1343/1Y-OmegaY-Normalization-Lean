import cli.Draw

/-! # Every generated word has a short, computable, accepted certificate -/
namespace OneY.Normalization.Route
open Numeric RootIndexed Machine Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {s t u v : Expr} {i j a b c d L K n : Nat} {z : RootAddress}

def witness (s : Expr) : Path :=
  if 1 < length s then ⟨digit s 1,0,draw s (length s-1) 1⟩
  else ⟨1,2-length s,[]⟩

theorem witness_bound (s : Expr) : (witness s).rounds.length ≤ length s - 1 := by
  unfold witness
  split
  · exact draw_bound _ _ _
  exact Nat.zero_le _

theorem witness_ok (s : Expr) (g : Generated s) : verify (witness s) s = true := by
  unfold witness
  split
  · rename_i h
    have p := (standard_iff s).mpr g
    rw [isStandard,dif_pos h] at p
    have a := draw_ok s (length s-1) 1 (by decide) h le_rfl ((afterRaise_iff _ _).mp p)
    let q : Path := ⟨digit s 1,0,draw s (length s-1) 1⟩
    have v : q.start = raised s 1 (by decide) h := by
      apply Expr.ext
      change [1,digit s 1+1] = s.values.take 1 ++ [digit s 1+1]
      rw [first_one s (by unfold length at h;omega)]
      rfl
    have u : run (length s) q.start q.rounds = some s := by rw [v];exact a
    change verify q s = true
    rw [verify,if_pos (show 0 < q.height ∧ q.deletions ≤ 2 from ⟨digit_pos s 1,Nat.zero_le _⟩),u]
    simp
  · rename_i h
    let q : Path := ⟨1,2-length s,[]⟩
    have v : q.start = s := by
      apply Expr.ext
      change [1,2].take (2-(2-s.values.length)) = s.values
      unfold length at h
      by_cases e : s.values.length = 0
      · rw [e,List.eq_nil_of_length_eq_zero e]
        rfl
      have f := first_one s (by omega)
      rw [List.take_of_length_le (by omega)] at f
      rw [f]
      rfl
    have u : run (length s) q.start q.rounds = some s := by rw [v];rfl
    have k : q.deletions ≤ 2 := Nat.sub_le _ _
    change verify q s = true
    rw [verify,if_pos (show 0 < q.height ∧ q.deletions ≤ 2 from ⟨Nat.zero_lt_succ _,k⟩),u]
    simp

theorem witness_iff (s : Expr) : verify (witness s) s = true ↔ Generated s :=
  ⟨generated_of_verify,witness_ok s⟩

theorem short_path_iff (s : Expr) :
    Generated s ↔ ∃ p : Path, p.rounds.length ≤ length s - 1 ∧ verify p s = true :=
  ⟨fun h => ⟨witness s,witness_bound s,witness_ok s h⟩,fun ⟨_,_,e⟩ => generated_of_verify e⟩

theorem normalization_witness (s : Expr) :
    let t := normalizeLarge s
    verify (witness t) t = true ∧ (witness t).rounds.length ≤ length t - 1 ∧ rank t = rank s :=
  ⟨witness_ok _ (normalization s).1, witness_bound _, (normalization s).2.1⟩

end OneY.Normalization.Route
