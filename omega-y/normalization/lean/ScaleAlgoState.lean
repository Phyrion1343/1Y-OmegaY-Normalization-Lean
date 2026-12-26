import ScaleAlgoCore

/-!
Cache each new table, then recurse with the well-founded relation on the actual guarded edits. No step budget is used.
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
variable {U' R' R₀ R₁ : Sheet}
theorem Records.unique (u : Records A R') (v : Records B R') : A = B := by
  have h := u.len.symm.trans v.len
  refine Table.ext h ?_
  exact fun {_ _ _} l => (u.shows l).mem.symm.trans (v.shows (h ▸ l)).mem

/-- Materialize before constructing the function closure. Without the finite
array wrapper, the evaluator can recompute a table on every lookup. -/
@[noinline] def fromArray (a : Array Col) : Sheet :=
  ⟨a.size,fun j => a[j]?.getD []⟩

def Sheet.cache (R : Sheet) : Sheet :=
  fromArray (Array.ofFn (n:=R.n) fun i => distinct (R.cols i.val))

theorem Records.cache (v : Records A R') : Records A R'.cache := by
  refine ⟨by simp only [Sheet.cache,fromArray,Array.size_ofFn,v.len],?_⟩
  intro j l k i
  have g : j < R'.n := v.len.symm ▸ l
  simp only [Sheet.cache,fromArray,Array.getElem?_ofFn,dif_pos g,Option.getD_some,
    in_distinct]
  exact (v.shows l).mem

structure State where
  raw : Sheet
  valid : ∃ A, Records A raw ∧ Ordered A

def Smaller (s t : State) :=
  ∃ A B, Records A t.raw ∧ Records B s.raw ∧ CoreStep A B

theorem states_wf : WellFounded Smaller := by
  have z : ∀ A : Table, ∀ s : State, Records A s.raw → Acc Smaller s := by
    intro A
    induction A using core_terminates.induction with
    | h A ih =>
      intro s v
      apply Acc.intro
      rintro t ⟨X,B,u,w,b⟩
      obtain rfl := u.unique v
      exact ih B b t w
  constructor
  intro t
  obtain ⟨A,u,_⟩ := t.valid
  exact z A t u

instance : WellFoundedRelation State := ⟨Smaller,states_wf⟩

theorem progress (u : Records A R') (o : Ordered A) (h : core R' = some U') :
    ∃ B, CoreStep A B ∧ Records B U' := by
  have w := core_ok u o
  rw [h] at w
  exact w

def advance (s : State) (h : core s.raw = some R') : State where
  raw := R'.cache
  valid := by
    obtain ⟨A,u,o⟩ := s.valid
    obtain ⟨B,e,b⟩ := progress u o h
    obtain ⟨_,w⟩ := e.edit.change
    exact ⟨B,b.cache,w.valid⟩

theorem decreases (s : State) (h : core s.raw = some R') : Smaller (advance s h) s := by
  obtain ⟨A,u,o⟩ := s.valid
  obtain ⟨B,e,b⟩ := progress u o h
  exact ⟨A,B,u,b.cache,e⟩

def run (s : State) : Sheet :=
  match h : core s.raw with
  | none => s.raw
  | some _ => run (advance s h)
termination_by s
decreasing_by exact decreases s h

theorem run_ok (s : State) (e : Expr) (u : Records A s.raw) (g : Edits (code e) A) :
    Records (code (normal e)) (run s) := by
  induction s using states_wf.induction generalizing A with
  | h s ih =>
    have o := (g.preserve (code_order e)).1
    rw [run]
    split
    · next z =>
      have y := core_ok u o
      rw [z] at y
      have b := g.normal (fun h => (CoreStep.exists_iff o).mp h y)
      rwa [←b]
    next R z =>
      obtain ⟨B,t,v⟩ := progress u o z
      exact ih _ (decreases s z) v.cache (g.tail t.edit)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.states_wf
#print axioms OmegaY.Normalization.Scale.Machine.run_ok
