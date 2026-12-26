import ScaleAlgoInitial

/-!
Greedy inversion at one source. The remaining value exceeds precisely the proper partial sums of the desired initial segment.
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
variable {L' J' G' : List Addr}
def cost (P : Weights) (i : Nat) : Cost := fun k => P (k,i)

theorem need_bound (u : Shows A M n) (v : Reads A x C) (w : satisfies M n P')
    (o : Ordered A) (l : i < n) (t : i < x) (r : L'.Pairwise (· < ·))
    (q : ∀ h, h ∈ L' ↔ (h,i) ∈ C) :
    partialValue P' C (i+1) - mass P' (M i) ≤ (L'.map (cost P' i)).sum := by
  rw [partialValue_next,fiber_eq q,cost_eq _ _ r]
  exact Nat.sub_le_iff_le_add'.mpr (Nat.add_le_add_right (prefix_le u v w o l t) _)

theorem need_last (u : Shows A M n) (v : Reads A x C) (w : satisfies M n P')
    (l : i < n) (r : (L' ++ [K]).Pairwise (· < ·))
    (q : ∀ h, h ∈ L' ++ [K] ↔ (h,i) ∈ C) :
    (L'.map (cost P' i)).sum < partialValue P' C (i+1) - mass P' (M i) := by
  have h := List.pairwise_append.mp r
  have b : A K i x := v.mp ((q K).mp (by simp))
  have s : (tag i L').toFinset ⊆ fiber C i := by
    rintro ⟨k,j⟩ z
    obtain ⟨zz,rfl⟩ := mem_tag.mp (List.mem_toFinset.mp z)
    exact mem_fiber.mpr ⟨(q _).mp (List.mem_append.mpr (.inl zz)),rfl⟩
  have y : (K,i) ∉ (tag i L').toFinset := by
    intro z
    exact (lt_irrefl _) (h.2.2 _ (mem_tag.mp (List.mem_toFinset.mp z)).1 _ List.mem_cons_self)
  have e := threshold u v w l b _ s y
  rw [cost_eq _ _ h.1] at e
  exact Nat.lt_sub_iff_add_lt'.mpr e

theorem spend_exact (u : Shows A M n) (v : Reads A x C) (w : satisfies M n P')
    (o : Ordered A) (l : i < n) (t : i < x) (r : L'.Pairwise (· < ·))
    (q : ∀ h, h ∈ L' ↔ (h,i) ∈ C) (W : List Addr) :
    spend (cost P' i) (L' ++ W) (partialValue P' C (i+1) - mass P' (M i)) = (L',0) := by
  have b := need_bound u v w o l t r q
  rcases List.eq_nil_or_concat L' with h|⟨J,k,h⟩
  · subst L'
    rw [List.map_nil,List.sum_nil] at b
    rw [Nat.eq_zero_of_le_zero b,spend_zero]
  rw [List.concat_eq_append] at h
  subst L'
  rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at b
  rw [List.append_assoc]
  exact spend_stop k (need_last u v w l r q) b W

def pick (P : Weights) (E : Col) (i d : Nat) : List Addr :=
  if d ≤ mass P E then []
  else reachKeys (cost P i) i (menu E i) (d-mass P E)

theorem pick_eq (u : Shows A M n) (v : Reads A x C) (w : satisfies M n P')
    (o : Ordered A) (l : i < n) (t : i < x) :
    ∃ L, L.Pairwise (· < ·) ∧ (∀ h, h ∈ L ↔ (h,i) ∈ C) ∧
      pick P' (M i) i (partialValue P' C (i+1)) = L := by
  let a := partialValue P' C (i+1) - mass P' (M i)
  let b := roof C + a
  obtain ⟨L,W,e,q⟩ := fiber_initial (u l) v (Nat.le_add_right _ a)
  have r := options_sorted (u l) b
  rw [e] at r
  have f := (List.pairwise_append.mp r).1
  have z := spend_exact u v w o l t f q W
  refine ⟨L,f,q,?_⟩
  rw [pick]
  split
  · next h =>
    rw [Nat.sub_eq_zero_of_le h,spend_zero] at z
    exact (Prod.mk.inj z).1
  rw [reachKeys_eq _ _ (show a ≤ b from Nat.le_add_left _ _) (head_weight u w l)]
  rw [← optionsAt,e,z]

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.spend_exact
#print axioms OmegaY.Normalization.Scale.Machine.pick_eq
