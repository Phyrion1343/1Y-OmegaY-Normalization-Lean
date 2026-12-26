import ScaleAlgoSuccessor

/-!
Copy one column along a simultaneous change of coordinates. Each group is computed once, from its largest source bit.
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
def strength (C : Col) (i : Nat) : Option Addr :=
  ((C.filter fun z => decide (z.2 = i)).map Prod.fst).max?

theorem strength_eq (v : Reads A x C) (b : Edge A i x k) :
    strength C i = some k := by
  apply List.max?_eq_some_iff.mpr
  refine ⟨List.mem_map.mpr ⟨(k,i),List.mem_filter.mpr ⟨v.mpr b.bit,decide_eq_true rfl⟩,rfl⟩,?_⟩
  intro g u
  obtain ⟨⟨h,r⟩,z,rfl⟩ := List.mem_map.mp u
  obtain ⟨y,e⟩ := List.mem_filter.mp z
  obtain rfl : r = i := of_decide_eq_true e
  exact b.high (v.mp y)

theorem strength_bit (v : Reads A x C) (b : strength C i = some k) :
    A k i x := by
  obtain ⟨⟨h,r⟩,z,e⟩ := List.mem_map.mp (List.max?_mem b)
  obtain ⟨y,d⟩ := List.mem_filter.mp z
  obtain rfl : r = i := of_decide_eq_true d
  exact e ▸ v.mp y

def columnAt (M : Mat) (a d i : ℕ) (k : Addr) : Col :=
  let r := push a d i
  let h := k.map (push a d)
  through (M r) r h ++
    (M r).filter fun z => decide (pull a d z.2 = i ∧ z.1 ≤ h)

def copy (M : Mat) (a d x : Nat) (C : Col) : Col :=
  (List.range x).flatMap fun i =>
    match strength C i with
    | none => []
    | some k => columnAt M a d i k

local notation "μ" => push a d

theorem columnAt_iff {g' : Addr} (u : Reads B (μ i) C) (b : Loc B (μ i) (k.map (μ))) :
    (g',t) ∈ (through C (μ i) (k.map (μ)) ++ C.filter fun z =>
      decide (pull a d z.2 = i ∧ z.1 ≤ k.map (μ))) ↔
      Group (μ) i t ∧ B.Foot g' t (μ i) ∧ g' ≤ k.map (μ) := by
  simp only [List.mem_append,through_iff u b,List.mem_filter,decide_eq_true_eq,u.mem]
  constructor
  · rintro (⟨rfl,h,y⟩|⟨z,e,y⟩)
    · exact ⟨.last (pushMono _ _) _,.inl ⟨rfl,h⟩,y⟩
    exact ⟨by rw [← e];exact Group.pushPull _ _ _,.inr z,y⟩
  rintro ⟨f,⟨rfl,h⟩|h,y⟩
  · exact .inl ⟨rfl,h,y⟩
  exact .inr ⟨h,f.pull_eq,y⟩

theorem copied (z : Slide A B a d n) (u : Shows B M (μ x)) (l : x < n) (a' : a < x)
    (v : Reads A x C) : Reads B (μ x) (copy M a d x C) := by
  intro g t
  constructor
  · intro b
    obtain ⟨i,y,q⟩ := List.mem_flatMap.mp b
    have r := List.mem_range.mp y
    cases e : strength C i with
    | none => simp [e] at q
    | some k =>
      rw [e] at q
      have h := strength_bit v e
      have s := z.loc_map (r.trans l) (loc h)
      obtain ⟨a',j,w⟩ := (columnAt_iff (g':=g) (t:=t) (u (z.strict r)) s).mp q
      exact (z.member l r a').mpr ⟨j,k,h,w⟩
  intro p
  let i := pull a d t
  have f : Group (μ) i t := .pushPull _ _ _
  have r : i < x := by
    have s := lt p
    rw [push_right a'.le] at s
    have b : i ≤ x-1 := pull_le_iff.mpr (by rw [push_right (by omega : a ≤ x-1)];omega)
    omega
  obtain ⟨j,k,h,e⟩ := z.back l r f p
  obtain ⟨K,y⟩ := (touch h).edge
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr r,?_⟩
  rw [strength_eq v y]
  have b := z.loc_map (r.trans l) (loc y.bit)
  exact (columnAt_iff (u (z.strict r)) b).mpr
    ⟨f,j,e.trans ((Addr.strict z.strict).monotone (y.high h))⟩

theorem copy_eq (z : Slide A B a d (x+1)) (u : Shows B M (x+d)) (b : a < x)
    (v : Reads A x C) : Reads B (x+d) (copy M a d x C) := by
  rw [← push_right b.le] at u ⊢
  exact copied z u (Nat.lt_succ_self _) b v

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.copy_eq
