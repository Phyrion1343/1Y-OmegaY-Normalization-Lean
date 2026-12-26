import ScaleAlgoTotals

/-!
A single moving control column. All shorter prefixes have already passed the return tests. Only at the first excess is a shortest controller selected.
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
def seek (M : Mat) : ℕ → ℕ → ℕ → ℕ
  | 0,_,t => t
  | n+1,m,t =>
    let a := anchor M m
    let E := predicted M a (m-a) t
    if dom (M t) E t then
      if dom E (M t) t then seek M n m (t+1) else seek M n t (t+1)
    else t

def cursor (M : Mat) (n : ℕ) :=
  if 1 < n then seek M (n-2) 1 2 else n

def detect (M : Mat) (n : ℕ) : Option (Nat × Nat) :=
  let t := cursor M n
  if t < n then (choice M t).map fun m => (m,t) else none

theorem choice_none (u : Shows A M A.n) (o : Ordered A) (l : j < A.n) :
    choice M j = none ↔ ¬∃ a m, Blocks A a m j := by
  rw [choice,List.argmin_eq_none]
  constructor
  · rintro h ⟨a,m,e,G,k,t⟩
    have z := (accepts_iff u l e.start t).mpr e
    have v : m ∈ (List.range j).filter (fun r => decide (accepts M r j)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr e.start,decide_eq_true z⟩
    rw [h] at v
    exact List.not_mem_nil v
  intro b
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m p
  have v : accepts M m j := of_decide_eq_true (List.mem_filter.mp p).2
  obtain ⟨G,k,a,h⟩ := o.rise v.1 (v.2.1.trans l)
  exact b ⟨_,_,(accepts_iff u l v.2.1 h).mp v,_,_,h⟩

theorem no_choice_before (u : Shows A M A.n) (o : Ordered A) (l : t ≤ A.n)
    (v : Standard (A.take t)) : ∀ j < t, ¬choice M j ≠ none := by
  intro j b q
  apply q
  rw [choice_none u o (b.trans_le l)]
  rintro ⟨a,m,h⟩
  have e : j < (A.take t).n := by rw [take_n,min_eq_left l];exact b
  have g := h.change ((take_same A t).restrict b) e
  exact v.regular g.1.period

theorem seek_predicted (u : Shows A M A.n) (v : Rise A G m K a)
    (l : m < t) (b : t < A.n) (s : Same Z A t)
    (w : Slide Z Z a (m-a) (A.n+1)) :
    Reads Z t (predicted M (anchor M m) (m - anchor M m) t) := by
  have h := v.peak.left
  rw [anchor,rise_index v (u.restrict (l.trans b).le) (u (l.trans b))]
  have f : t = t-(m-a)+(m-a) := by omega
  exact predicted_ok u (j:=t-(m-a)) (by omega) f
    ((w.restrict (by omega)).source (s.symm.restrict (by omega))) s b.le (by omega)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.no_choice_before
