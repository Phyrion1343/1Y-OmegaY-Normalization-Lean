import ScaleNormalization

/-!
Partial column values. Reading a column from the right removes a sum over the bits of a single source at a time.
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
/-- Earlier sources only, including the initial unit. -/
def partialValue (P : Weights) (C : Col) (i : ℕ) :=
  1 + ∑ p ∈ C.toFinset with p.2 < i, P p

def fiber (C : Col) (i : ℕ) : Finset Bit := C.toFinset.filter fun p => p.2 = i

theorem mem_fiber : (k,j) ∈ fiber C i ↔ (k,j) ∈ C ∧ j=i := by
  simp only [fiber,mem_filter,List.mem_toFinset]

theorem partialValue_next (P : Weights) (C : Col) (i : ℕ) :
    partialValue P C (i+1) = partialValue P C i + (fiber C i).sum P := by
  have a : (C.toFinset.filter fun p => p.2 < i+1) =
      (C.toFinset.filter fun p => p.2 < i) ∪ fiber C i := by
    ext ⟨K,j⟩
    simp only [mem_union,mem_filter,mem_fiber,List.mem_toFinset,Nat.lt_succ_iff,le_iff_lt_or_eq]
    tauto
  have b : Disjoint (C.toFinset.filter fun p => p.2 < i) (fiber C i) := by
    rw [disjoint_left]
    rintro ⟨K,j⟩ h v
    exact (mem_filter.mp h).2.ne (mem_fiber.mp v).2
  rw [partialValue,partialValue,a,sum_union b,add_assoc]

theorem partialValue_full (u : Reads A x C) (P : Weights) :
    partialValue P C x = mass P C := by
  rw [partialValue,mass_eq,filter_true_of_mem]
  rintro ⟨h,i⟩ b
  exact Table.lt (u.mp (List.mem_toFinset.mp b))

theorem partialValue_ext (P : Weights) (v : ∀ t < i, ∀ h, (h,t) ∈ C ↔ (h,t) ∈ E) :
    partialValue P C i = partialValue P E i := by
  have w : (C.toFinset.filter fun p => p.2 < i) = E.toFinset.filter fun p => p.2 < i := by
    ext ⟨h,t⟩
    simp only [mem_filter,List.mem_toFinset]
    exact and_congr_left fun b => v t b h
  rw [partialValue,w];rfl

theorem partialValue_extend (l : i ≤ j) (v : partialValue P' C i < partialValue P' E i)
    (z : ∀ t, i ≤ t → t < j → ∀ h, (h,t) ∈ C ↔ (h,t) ∈ E) :
    partialValue P' C j < partialValue P' E j := by
  induction l with
  | refl => exact v
  | @step t l ih =>
    have h : fiber C t = fiber E t := by
      ext ⟨K,r⟩
      simp only [mem_fiber]
      exact and_congr_left fun e => z _ (e.symm ▸ l) (e.symm ▸ Nat.lt_succ_self _) _
    rw [Nat.succ_eq_add_one,partialValue_next,partialValue_next,h]
    exact Nat.add_lt_add_right (ih fun r b g => z r b (Nat.lt_succ_of_lt g)) _

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.partialValue_next
