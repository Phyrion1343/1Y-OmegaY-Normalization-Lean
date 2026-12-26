import ScaleAlgoFail

/-!
An exhaustive scan over finite return periods. Both minimality requirements follow from the existence of an earliest shortest excess.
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
def choice (M : Mat) (t : Nat) : Option Nat :=
  ((List.range t).filter (fun m => decide (accepts M m t))).argmin (period M)

def column (M : Mat) (n : Nat) :=
  first n (fun t => choice M t ≠ none)

def locate (M : Mat) (n : Nat) : Option (Nat × Nat) :=
  let t := column M n
  if t < n then (choice M t).map fun m => (m,t) else none

theorem accepted (r : Shows A M A.n) (o : Ordered A) (l : t < A.n)
    (v : accepts M m t) : Excess A (anchor M m) m t := by
  have x := v.2.1.trans l
  obtain ⟨_,_,_,y⟩ := o.rise v.1 x
  rw [anchor,rise_index y (r.restrict x.le) (r x)]
  exact (accepts_iff r l v.2.1 y).mp v

theorem shortest_mem (r : Shows A M A.n) (o : Ordered A) (v : Shortest A a m t) :
    anchor M m = a ∧
      m ∈ (List.range t).filter (fun m => decide (accepts M m t)) := by
  obtain ⟨G,K,b⟩ := v.controller o
  have x := v.bad.start
  have y := v.bad.bound_end
  exact ⟨rise_index b (r.restrict (x.trans y).le) (r (x.trans y)),
    List.mem_filter.mpr ⟨List.mem_range.mpr x,decide_eq_true ((accepts_iff r y x b).mpr v.bad)⟩⟩

theorem locate_at (r : Shows A M A.n) (o : Ordered A) (v : Shortest A a m t) :
    column M A.n ≤ t := by
  apply first_le v.bad.bound_end
  intro z
  have h := (shortest_mem r o v).2
  rw [List.argmin_eq_none.mp z] at h
  contradiction

theorem locate_none (r : Shows A M A.n) (o : Ordered A)
    (b : locate M A.n = none) : Regular A := by
  by_contra z
  obtain ⟨_,_,t,v⟩ := not_regular z
  have e := (locate_at r o v).trans_lt v.bad.bound_end
  have s : choice M (column M A.n) ≠ none := first_ok e
  unfold locate at b
  simp only [if_pos e,Option.map_eq_none_iff] at b
  exact s b

theorem locate_ok (r : Shows A M A.n) (o : Ordered A)
    (b : locate M A.n = some (m,t)) : Shortest A (anchor M m) m t := by
  unfold locate at b
  have e : t < A.n ∧ column M A.n = t ∧ choice M t = some m := by
    dsimp only at b
    split at b
    · next h =>
      obtain ⟨y,f,u⟩ := Option.map_eq_some_iff.mp b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      exact ⟨h,rfl,f⟩
    contradiction
  obtain ⟨m',least,_⟩ := List.argmin_eq_some_iff.mp e.2.2
  have v := accepted r o e.1 (of_decide_eq_true (List.mem_filter.mp m').2)
  have bad : ¬Regular A := fun h => h v.period
  obtain ⟨a',m'',t',h⟩ := not_regular bad
  have l : t ≤ t' := e.2.1 ▸ locate_at r o h
  have z : t = t' := l.eq_or_lt.resolve_right (by
    intro u
    obtain ⟨_,_,_,rfl,q⟩ := v
    exact h.prior.block u q)
  subst t'
  obtain ⟨a0,s⟩ := shortest_mem r o h
  have q := least _ s
  rw [period,period,a0] at q
  exact ⟨v,h.prior,fun ⦃_ _⦄ y => q.trans (h.least y)⟩

theorem locate_iff (r : Shows A M A.n) (o : Ordered A) :
    locate M A.n = none ↔ Regular A := by
  refine ⟨locate_none r o,?_⟩
  intro v
  cases z : locate M A.n with
  | none => rfl
  | some p => exact (v (locate_ok r o z).bad.period).elim

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.locate_iff
#print axioms OmegaY.Normalization.Scale.Machine.locate_ok
