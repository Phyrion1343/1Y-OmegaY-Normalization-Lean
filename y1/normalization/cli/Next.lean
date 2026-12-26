import cli.TakeRound

/-! # The first disagreement with an expanded raised prefix -/
namespace OneY.Normalization.Route
open Numeric RootIndexed Machine Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {s t u v : Expr} {i j a b c d L K n : Nat} {z : RootAddress}

def mismatch (s : Expr) (ys : List Nat) :=
  first s.values.length (fun j => s.values[j]? ≠ ys[j]?)

theorem mismatch_eq (e : v.values.length = s.values.length)
    (l : s.values.length ≤ mismatch s v.values) : s = v := by
  have m : Matches s v s.values.length := by
    intro j h
    by_contra n
    exact (Nat.not_lt_of_ge l) (Nat.lt_of_le_of_lt (first_le (P:=fun j => s.values[j]? ≠ v.values[j]?) h n) h)
  have a := m.take
  rw [List.take_length,List.take_of_length_le e.le] at a
  exact Expr.ext a

theorem mismatch_lt (e : v.values.length = s.values.length) (m : Matches s v (i+1))
    (p : ExpansionPath v s) (b : j = mismatch s v.values) (l : j < s.values.length) :
    i < j ∧ Matches s v j ∧ digit s j < digit v j := by
  have neq : s.values[j]? ≠ v.values[j]? := by
    subst j
    exact first_ok (P:=fun j => s.values[j]? ≠ v.values[j]?) l
  have ag : Matches s v j := by
    intro x h
    by_contra ne
    have z : mismatch s v.values ≤ x := first_le (P:=fun j => s.values[j]? ≠ v.values[j]?) (h.trans l) ne
    omega
  have w : j < v.values.length := by omega
  have d : digit s j ≠ digit v j := by
    simp only [digit,List.getElem?_eq_getElem l,List.getElem?_eq_getElem w,Option.getD_some] at neq ⊢
    exact fun eq => neq (congrArg some eq)
  have n : ¬ digit v j < digit s j := fun h => path_not_lt p (ag.flip.lt w l h)
  exact ⟨Nat.lt_of_not_ge (fun h => neq (m j (by omega))),ag,by omega⟩

/-- Pick the first strict drop if there is one. Otherwise the last round
lands directly on the entire target. -/
def pick (s : Expr) (i : Nat) (hi : 0 < i) (hs : i < s.values.length) : Nat × Round :=
  let u := raised s i hi hs
  let L := s.values.length
  let a := (snapshot u (L-i) L).getD ⟨0,0,[]⟩
  let j := mismatch s a.digits
  let x := min j (L-1)
  let c := if j < L then digit s x + 1 else digit s x
  (j,frame u a.root x (a.digits[x]?.getD 1) c)

theorem active (hi : 0 < i) (hs : i < s.values.length) : ∃ z, Bad (raised s i hi hs) z := by
  let t := raised s i hi hs
  obtain ⟨len,tail⟩ := raised_shape hi hs
  change t.values.length-1 = i at len
  change digit t i = digit s i+1 at tail
  have ne : findBadRoot t.values t.legal (t.values.length-1) ≠ none := by
    intro hn
    have e := ofSequence_rootsOne t.values t.legal _ ((findBadRoot_none_iff _ _ _).mp hn)
    change digit t (t.values.length-1) = 1 at e
    rw [len,tail] at e
    have := digit_pos s i
    omega
  exact Option.ne_none_iff_exists'.mp ne

theorem pick_eq (hi : 0 < i) (hs : i < s.values.length) (g : Bad (raised s i hi hs) z)
    (d : v = ceiling s i hi hs) (b : j = mismatch s v.values) :
    pick s i hi hs =
      (j,frame (raised s i hi hs) z.column (min j (s.values.length-1))
        (digit v (min j (s.values.length-1)))
        (if j < s.values.length then digit s (min j (s.values.length-1)) + 1
        else digit s (min j (s.values.length-1)))) := by
  unfold pick
  unfold Bad at g
  subst j v
  dsimp only
  rw [snapshot_eq,g,ceiling,compute_eq]
  rfl

end OneY.Normalization.Route
