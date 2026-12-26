import ScaleBuild

/-!
The abstract step relation is both sound and complete for the
original weak-magma expansion. The produced child is fixed even if
a different auxiliary completion is used for the temporary last column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open Expansion.Dynamics (Expr diagram diagram_build)
variable {s t : Expr} {i j m n x a k : Nat} {h : Addr} {front tail : List Nat} {last : Nat}
theorem result_of_tiles {B : Table} (w : len s = x+1)
    (p : (code s).Peak x h a) (v : p.down.Tiles B a x n)
    (l : Table.border x a n ≤ B.n) :
    B.take (Table.border x a n) = code (Dynamics.next s n) := by
  obtain ⟨C,e,_,t,g⟩ := actual w p n
  rw [g]
  have c : Table.border x a n ≤ C.n := Nat.le_of_lt e.ge
  exact Table.take_eq (((v.agree t p.left).restrict (Nat.le_succ _)).trans
    (Table.take_same _ _).symm) l (Nat.min_eq_left c)

theorem step_table (e : Dynamics.Step t s) : Table.Goes (code t) (code s) := by
  obtain ⟨ne,n,rfl⟩ := e
  have w : 0 < len s := List.length_pos_iff.mpr ne
  have l : len s = len s - 1 + 1 := (Nat.sub_add_cancel w).symm
  have v := (code_n s).trans l
  rcases (code s).split_last (len s-1) with b|⟨h,a,p⟩
  · rw [blank_code l b]
    exact .pop v b
  obtain ⟨B,y,_,u,g⟩ := actual l p n
  rw [g]
  exact .copy v p u (Nat.le_of_lt y.ge)

theorem table_step {B : Table} (e : Table.Goes B (code s)) :
    ∃ t, Dynamics.Step t s ∧ B = code t := by
  cases e with
  | @pop _ x w b =>
    rw [code_n] at w
    have ne : s.val ≠ [] := List.length_pos_iff.mp (show 0 < len s by omega)
    exact ⟨_,⟨ne,0,rfl⟩,(blank_code w b 0).symm⟩
  | @copy _ C x h a n w p u l =>
    rw [code_n] at w
    have ne : s.val ≠ [] := List.length_pos_iff.mp (show 0 < len s by omega)
    exact ⟨_,⟨ne,n,rfl⟩,result_of_tiles w p u l⟩

theorem table_iff {B : Table} : Table.Goes B (code s) ↔ ∃ t, Dynamics.Step t s ∧ B = code t :=
  ⟨table_step,by rintro ⟨t,h,rfl⟩; exact step_table h⟩

theorem code_goes : Table.Goes (code t) (code s) ↔ Dynamics.Step t s := by
  refine ⟨fun e => ?_,step_table⟩
  obtain ⟨v,u,w⟩ := table_step e
  exact (code_injective w).symm ▸ u

theorem Table.Goes.ordered {A B : Table} (s : Table.Goes B A) (e : A.Ordered) : B.Ordered := by
  obtain ⟨x,rfl⟩ := e.represent
  obtain ⟨u,_,rfl⟩ := table_step s
  exact code_order u

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.result_of_tiles
#print axioms OmegaY.Normalization.Scale.table_iff
