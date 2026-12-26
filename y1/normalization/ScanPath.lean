import Reduction

/-!
# Finite prefix search on the original numeric expansion

For comparison against a target of width n it suffices to expand up
to width n, then take n entries. This also works for a nonstandard
source. It uses comparability of descendants of one word.
-/
namespace OneY.Normalization
open Numeric
open ZeroY (SeqLt Expr ExprLt)
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {s t u : Expr}

theorem path_not_lt (p : ExpansionPath s t) : ¬ ExprLt s t := by
  rcases p.eq_or_strictDescent with rfl | h
  · exact ZeroY.exprLt_irrefl _
  · exact SeqLt.asymm (exprLt_of_strictDescent h)

theorem common_path (ps : ExpansionPath u s) (pt : ExpansionPath u t)
    (e : ¬ ExprLt s t) : ExpansionPath s t := by
  rcases ZeroY.exprLt_trichotomy s t with rfl | h | h
  · exact .refl _
  · exact False.elim (e h)
  · exact path_of_strictDescent ((descendants_exprLt_iff wf pt ps).mp h)

theorem take_lt_extend {v w : List Nat} {n : Nat} (h : SeqLt (v.take n) w)
    (hw : w.length ≤ n) : SeqLt v w := by
  induction n generalizing v w with
  | zero =>
    rw [show w = [] from List.eq_nil_of_length_eq_zero (by omega),List.take_zero] at h
    cases h
  | succ n ih =>
    cases v with
    | nil => simpa using h
    | cons a v =>
      rw [List.take_succ_cons] at h
      cases h with
      | head l => exact .head l
      | tail _ l => exact .tail _ (ih l (by simpa using hw))

theorem path_cut (p : ExpansionPath s t) (n : Nat) (hw : t.values.length ≤ n) :
    ExpansionPath (s.take n) t :=
  common_path (path_take s n) p (fun lt => path_not_lt p (take_lt_extend lt hw))

theorem path_via_copy (p : ExpansionPath s t) (ne : s ≠ t)
    (k : Nat) (h : t.values.length ≤ (expand s k).values.length) :
    ExpansionPath (expand s k) t := by
  rcases p.eq_or_first_step with e | ⟨v,hv,hp⟩
  · exact False.elim (ne e.symm)
  obtain ⟨_,j,rfl⟩ := step_iff_nonempty.mp hv
  rcases Nat.le_total j k with g | g
  · exact (expand_reaches_earlier s g).trans hp
  · have c := path_cut hp _ h
    have eq : (expand s j).take (expand s k).values.length = expand s k :=
      Expr.ext (expandValues_nested_take _ _ g)
    rwa [eq] at c

def digit (s : Expr) (i : Nat) := s.values[i]?.getD 1

theorem digit_pos (s : Expr) (i : Nat) : 0 < digit s i := by
  unfold digit
  by_cases hi : i < s.values.length
  · rw [List.getElem?_eq_getElem hi]
    exact s.legal.1 _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.zero_lt_succ _

def Matches (s t : Expr) (i : Nat) : Prop := ∀ j, j < i → s.values[j]? = t.values[j]?

namespace Matches
variable {i : Nat}

theorem lt (m : Matches s t i) (hs : i < s.values.length) (ht : i < t.values.length)
    (h : digit s i < digit t i) : ExprLt s t := by
  apply SeqLt.of_first_difference hs ht m
  simpa only [digit, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem ht, Option.getD_some] using h

theorem succ (m : Matches s t i) (hs : i < s.values.length) (ht : i < t.values.length)
    (h : digit s i = digit t i) : Matches s t (i+1) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | l
  · simp only [digit, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem ht, Option.getD_some] at h
    rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht,h]
  · exact m _ l

theorem flip (m : Matches s t i) : Matches t s i := fun j h => (m j h).symm

theorem take (m : Matches s t i) : s.values.take i = t.values.take i := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < i
  · simpa [List.getElem?_take,hj] using m j hj
  · simp [hj]

end Matches

def ended (s : Expr) (i v : Nat) (hi : 0 < i) (hs : i < s.values.length) (hv : 0 < v) : Expr :=
  ⟨s.values.take i ++ [v], by
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact s.legal.1 _ (List.mem_of_mem_take h)
      · simp only [List.mem_singleton] at h
        rwa [h]
    · right
      rcases s.legal.2 with h | h
      · simp [h] at hs
      · have h0 : (s.values.take i).head? = some 1 := by
          cases i with
          | zero => omega
          | succ i => cases g : s.values <;> simp_all
        simp [List.head?_append,h0]⟩

def raised (s : Expr) (i : Nat) (hi : 0 < i) (hs : i < s.values.length) : Expr :=
  ended s i (digit s i+1) hi hs (Nat.zero_lt_succ _)

theorem raised_gt (s : Expr) (i : Nat) (hi : 0 < i) (hs : i < s.values.length) :
    ExprLt s (raised s i hi hs) := by
  change SeqLt s.values (s.values.take i ++ [digit s i+1])
  apply SeqLt.of_first_difference hs (by simp [Nat.le_of_lt hs])
  · intro j hj
    rw [List.getElem?_append_left (by simp [Nat.le_of_lt hs,hj])]
    simp [hj]
  · have e : (s.values.take i).length = i := by simp [Nat.le_of_lt hs]
    simp [List.getElem_append_right,e,digit,List.getElem?_eq_getElem hs]

theorem lower_ended (s : Expr) (i : Nat) (hi : 0 < i) (hs : i < s.values.length)
    (v w : Nat) (hv : 0 < v) (le : v ≤ w) :
    ExpansionPath (ended s i w hi hs (by omega)) (ended s i v hi hs hv) := by
  induction le with
  | refl => exact .refl _
  | @step w le ih =>
    have hw : 0 < w := Nat.lt_of_lt_of_le hv le
    exact (decrement (ended s i (w+1) hi hs (Nat.zero_lt_succ _))
        (ended s i w hi hs hw) (s.values.take i) w hw rfl rfl).trans ih

theorem reaches_raised {i : Nat} (m : Matches s t i) (hi : 0 < i)
    (hs : i < s.values.length) (ht : i < t.values.length) (g : digit s i < digit t i) :
    ExpansionPath t (raised s i hi hs) := by
  have eq : t.take (i+1) = ended s i (digit t i) hi hs (digit_pos t i) := by
    apply Expr.ext
    change t.values.take (i+1) = s.values.take i ++ [digit t i]
    rw [m.take,List.take_succ_eq_append_getElem ht]
    simp [digit,List.getElem?_eq_getElem ht]
  have p := path_take t (i+1)
  rw [eq] at p
  exact p.trans (lower_ended s i hi hs _ _ (Nat.zero_lt_succ _) g)

end OneY.Normalization
