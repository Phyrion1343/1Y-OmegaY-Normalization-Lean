import cli.Next

/-! # A route with at most one round per noninitial column -/
namespace OneY.Normalization.Route
open Numeric RootIndexed Machine Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {s t u v : Expr} {i j a b c d L K n : Nat} {z : RootAddress}

def draw (s : Expr) : Nat → Nat → List Round
  | 0, _ => []
  | k+1, i =>
    if h : 0 < i ∧ i < s.values.length then
      let q := pick s i h.1 h.2
      q.2 :: draw s k q.1
    else []

theorem draw_bound (s : Expr) (k i : Nat) : (draw s k i).length ≤ k := by
  induction k generalizing i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [draw]
    split
    · exact Nat.succ_le_succ (ih _)
    exact Nat.zero_le _

theorem draw_end (s : Expr) (k : Nat) (h : s.values.length ≤ i) : draw s k i = [] := by
  cases k with
  | zero => rfl
  | succ k => rw [draw,dif_neg (by omega)]

theorem draw_ok (s : Expr) (k : Nat) (i : Nat) (hi : 0 < i) (hs : i < s.values.length)
    (len : s.values.length-i ≤ k) (p : ExpansionPath (raised s i hi hs) s) :
    run s.values.length (raised s i hi hs) (draw s k i) = some s := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    let u := raised s i hi hs
    let v := ceiling s i hi hs
    let j := mismatch s v.values
    obtain ⟨z,g⟩ := active hi hs
    obtain ⟨w,ag,reach⟩ := ceiling_spec hi hs
    change v.values.length = s.values.length at w
    have q : ExpansionPath v s := reach.mp p
    have e : v = (expand u (s.values.length-i)).take s.values.length := by
      rw [show v = ceiling s i hi hs from rfl,ceiling,compute_eq]
    have pu : length u - 1 = i := (raised_shape hi hs).1
    rw [draw,dif_pos ⟨hi,hs⟩]
    dsimp only
    rw [pick_eq hi hs g (show v = _ from rfl) (show j = _ from rfl)]
    dsimp only
    by_cases l : j < s.values.length
    · obtain ⟨lt,m,d⟩ := mismatch_lt w ag q (show j = _ from rfl) l
      have hj := hi.trans lt
      have r : ExpansionPath (raised s j hj l) s := by
        have b := reaches_raised m hj l (by omega) d
        exact common_path b q (ZeroY.SeqLt.asymm (raised_gt s j hj l))
      have f : (raised s j hj l).values = v.values.take j ++ [digit s j + 1] := by
        change s.values.take j ++ _ = _
        rw [m.take]
      have one := frame_ok g e (by omega : length u-1 ≤ j) (by omega)
        (Nat.zero_lt_succ _) d f
      rw [if_pos l,min_eq_left (by omega : j ≤ s.values.length-1),run,one]
      exact ih j hj l (by omega) r
    · have h := Nat.le_of_not_lt l
      have sv := mismatch_eq w h
      let x := s.values.length-1
      have xs : x < s.values.length := by unfold x;omega
      have f : s.values = v.values.take x ++ [digit s x] := by
        rw [← sv,digit,List.getElem?_eq_getElem xs,Option.getD_some,
          ← List.take_succ_eq_append_getElem xs,show x+1 = s.values.length by unfold x;omega,
          List.take_length]
      have one := frame_ok g e (show length u-1 ≤ x by unfold x;omega)
        (by omega) (digit_pos s x) (le_of_eq (by rw [sv])) f
      rw [if_neg l,min_eq_right (by omega : s.values.length-1 ≤ j),run,one,draw_end s k h]
      rfl

end OneY.Normalization.Route
