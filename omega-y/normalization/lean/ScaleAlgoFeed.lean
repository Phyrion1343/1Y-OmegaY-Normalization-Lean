import ScaleAlgoCutoff

/-!
A left-to-right encoder pairing each completed column with its already computed weights. The table and the values carried for later columns are verified together.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
variable {P' V' : Weights}
open Finset
structure Feed where
  raw : Sheet
  bills : Weights

def Feed.Sound (s : Feed) (e : Expr) :=
  Records (code e) s.raw ∧ s.bills = weights s.raw.cols s.raw.n

@[noinline] def storeCost (f : Cost) (i : ℕ) (P : Weights) : Weights :=
  fun p => if p.2 = i then f p.1 else P p

@[noinline] def Feed.push (s : Feed) (C : Col) : Feed :=
  let n := s.raw.n
  let a := (distinct C).map fun p => (p.1,s.bills p)
  let f := fun K : Addr => 1 + (a.map fun p => if K < p.1 then p.2 else 0).sum
  ⟨⟨n+1,setAt s.raw.cols n C⟩,storeCost f n s.bills⟩

def Feed.put (s : Feed) (v : ℕ) :=
  s.push (byWeight s.raw.cols s.bills s.raw.n v)

def feed (xs : List Nat) : Feed :=
  xs.foldl Feed.put ⟨⟨0,fun _ => []⟩,fun _ => 0⟩

variable {R : Feed} {X' : Expr}

theorem weights_put (M : Mat) (l : n ≤ j) (C : Col) :
    weights (setAt M j C) n = weights M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b : n < j := l
    rw [weights,weights,ih b.le,show setAt M j C n = M n from if_neg b.ne]

theorem Feed.push_weights (u : R.bills = weights R.raw.cols R.raw.n) (C : Col) :
    (R.push C).bills = weights (R.push C).raw.cols (R.push C).raw.n := by
  simp only [Feed.push,weights,weights_put _ le_rfl,u,
    show setAt R.raw.cols R.raw.n C R.raw.n = C from if_pos rfl]
  rfl

theorem Feed.put_ok (s : R.Sound X') (r : 0 < len X') (m : ℕ) :
    (R.put (m+1)).Sound (snoc X' r m) := by
  obtain ⟨u,w⟩ := s
  have h := u.len.trans (code_n _)
  have v := u.shows
  rw [code_n] at v
  refine ⟨⟨by simp only [put,push,h,code_n,snoc_len],?_⟩,push_weights w _⟩
  simp only [put,push,h,code_n,snoc_len,w]
  exact (v.change (snoc_pre r m) le_rfl le_rfl).add (byWeight_snoc r v (weights_ok v) m)

theorem feed_ok (e : Expr) : (feed e.val).Sound e := by
  induction e using word_induction with
  | nil e h =>
    have l := List.length_eq_zero_iff.mp h
    refine ⟨?_,by rw [l];rfl⟩
    have p : (feed e.val).raw = build e.val := by rw [l];rfl
    rw [p];exact build_ok _
  | one e h =>
    have l := single_word h
    refine ⟨?_,?_⟩
    · have p : (feed e.val).raw = build e.val := by rw [l];rfl
      rw [p];exact build_ok _
    · rw [l]
      exact Feed.push_weights (R:=⟨⟨0,fun _ => []⟩,fun _ => 0⟩) rfl []
  | more e r m ih =>
    change (feed (e.val ++ [m+1])).Sound _
    rw [feed,List.foldl_append]
    exact Feed.put_ok ih r m

def quickInput (e : Expr) := (feed e.val).raw.cache

theorem quickInput_ok (e : Expr) : Records (code e) (quickInput e) :=
  (feed_ok e).1.cache

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.feed_ok
#print axioms OmegaY.Normalization.Scale.Machine.quickInput_ok
