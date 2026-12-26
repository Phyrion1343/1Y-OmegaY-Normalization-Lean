import ScaleAlgoPartial

/-!
Crossing a source threshold. Every included bit pays for every lower entry of that source, as well as an additional unit.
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
theorem pays_source (r : Reads A i (M i)) (v : Reads A x C) (b : A K i x)
    (z : satisfies M n P') (l : i < n) :
    mass P' (M i) < partialValue P' C i + P' (K,i) := by
  have h : ((M i).toFinset.filter fun p => ¬K < p.1) ⊆ C.toFinset.filter (fun p => p.2 < i) := by
    rintro ⟨k,j⟩ w
    obtain ⟨a,g⟩ := mem_filter.mp w
    have f := r.mp (List.mem_toFinset.mp a)
    have e := Table.lt f
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (v.mpr
      ((Table.branch b e (le_of_not_gt g)).mpr f)),e⟩
  have p := sum_le_sum_of_subset (f:=P') h
  have w := sum_filter_add_sum_filter_not (M i).toFinset (fun p => K < p.1) P'
  rw [mass_eq,partialValue,z l K,← w]
  omega

theorem threshold (u : Shows A M n) (v : Reads A x C) (z : satisfies M n P')
    (l : i < n) (b : A K i x) (S : Finset Bit)
    (s : S ⊆ fiber C i) (y : (K,i) ∉ S) :
    mass P' (M i) + S.sum P' < partialValue P' C (i+1) := by
  have m := pays_source (u l) v b z l
  have e : insert (K,i) S ⊆ fiber C i := insert_subset (mem_fiber.mpr ⟨v.mpr b,rfl⟩) s
  have a := sum_le_sum_of_subset (f:=P') e
  rw [sum_insert y] at a
  rw [partialValue_next]
  refine (Nat.add_lt_add_right m _).trans_le ?_
  rw [add_assoc]
  exact Nat.add_le_add_left a _

theorem prefix_le (u : Shows A M n) (v : Reads A x C) (z : satisfies M n P')
    (o : Ordered A) (l : i < n) (e : i < x) :
    partialValue P' C i ≤ mass P' (M i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [←partialValue_full (u l)]
    by_cases b : Agree (col A x) (col A i) i
    · exact le_of_eq (partialValue_ext _ fun t a h =>
        v.mem.trans ((b a).trans (u l).mem.symm))
    obtain ⟨j,h,f,t,g,w⟩ := Earlier.witness ⟨o e,b⟩
    have y := f.trans l
    have q := ih j f y (f.trans e)
    have r : fiber C j ⊆ fiber (M i) j := by
      rintro ⟨K,k⟩ a
      obtain ⟨d,rfl⟩ := mem_fiber.mp a
      refine mem_fiber.mpr ⟨(u l).mpr ?_,rfl⟩
      exact by_contra fun c => (A.fits i).incomparable (A.fits x) t g (v.mp d) c
    have p := threshold u (u l) z y t _ r (fun a => g (v.mp (mem_fiber.mp a).1))
    apply le_of_lt
    apply partialValue_extend (Nat.succ_le_of_lt f)
    · rw [partialValue_next];exact lt_of_le_of_lt (Nat.add_le_add_right q _) p
    intro k r f K
    exact v.mem.trans ((w k r f K).trans (u l).mem.symm)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.threshold
#print axioms OmegaY.Normalization.Scale.Machine.prefix_le
