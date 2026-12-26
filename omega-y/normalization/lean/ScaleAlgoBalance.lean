import ScaleAlgoMass

/-!
The exact conservation identity at a peak. Removing the peak restores precisely the part of its source above the cut, so the numerical value decreases by one.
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
theorem balance (p : Peak A x K y) (u : Reads A y C') (v : Reads A x C)
    (w : Reads p.down x E) :
    insert (K,y) E.toFinset = C.toFinset ∪ C'.toFinset.filter (fun b => K < b.1) := by
  ext ⟨k,i⟩
  simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_filter,List.mem_toFinset,
    Prod.mk.injEq,v.mem,w.mem,u.mem]
  rcases lt_or_ge i y with h|h
  · rw [p.left_iff h,p.before h]
    have := h.ne
    rcases le_or_gt k K with b|b
    · have := b.not_gt
      tauto
    · tauto
  have z : ¬A k i y := fun b => h.not_gt (Table.lt b)
  rw [p.right_iff h]
  constructor
  · rintro (⟨rfl,rfl⟩|e)
    · exact Or.inl p.bit
    · exact Or.inl e.1
  rintro (e|⟨e,_⟩)
  · rcases (p.high e).1.eq_or_lt with b|b
    · exact Or.inl ⟨b,le_antisymm ((p.high e).2 b) h⟩
    exact Or.inr ⟨e,b⟩
  exact (z e).elim

theorem mass_step (p : Peak A x K y) (u : Shows A M x) (v : Reads A x C)
    (w : Reads p.down x E) (z : satisfies M x P') :
    mass P' C = mass P' E + 1 := by
  have l : (K,y) ∉ E.toFinset :=
    fun h => lt_irrefl _ ((p.right_iff le_rfl).mp (w.mp (List.mem_toFinset.mp h))).2
  have d : Disjoint C.toFinset ((M y).toFinset.filter fun b => K < b.1) := by
    rw [Finset.disjoint_left]
    rintro ⟨k,i⟩ b t
    have f := p.high (v.mp (List.mem_toFinset.mp b))
    exact f.1.not_gt (Finset.mem_filter.mp t).2
  have r := congrArg (fun S : Finset Bit => S.sum P') (balance p (u p.left) v w)
  rw [Finset.sum_insert l,Finset.sum_union d,z p.left K] at r
  rw [mass_eq,mass_eq]
  rw [Nat.add_right_comm] at r
  rw [←Nat.add_right_cancel r,Nat.add_comm 1]

theorem mass_blank (u : Reads A x C) (w : A.Blank x) (P : Weights) :
    mass P C = 1 := by
  have h : C = [] := by
    cases C with
    | nil => rfl
    | cons b l =>
      obtain ⟨k,i⟩ := b
      exact (w (u.mp List.mem_cons_self)).elim
  rw [h,mass_eq];simp

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.mass_step
