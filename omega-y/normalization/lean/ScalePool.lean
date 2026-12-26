import ScaleBoundHeight

/-!
Finiteness of the alphabet at bounded width and leading degree.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Addr
variable {P H K k L g h : Addr} {a i j d e q n m t r : ℕ} {f : ℕ → ℕ}
def pool (m n : ℕ) := {k : Addr | k.Valid ∧ k.size ≤ m ∧ k.height ≤ n}

theorem pool_finite (m n : ℕ) : (pool m n).Finite := by
  induction m with
  | zero =>
    apply (Set.finite_singleton sky).subset
    rintro (_|⟨P,j,e⟩) ⟨_,z,_⟩
    · exact rfl
    exact ((Nat.not_succ_le_zero j) z).elim
  | succ m ih =>
    have u := ih.biUnion (t:=fun P => (tip P m) '' Set.Iio n)
      fun P _ => (Set.finite_Iio n).image _
    apply (ih.union u).subset
    rintro (_|⟨P,j,e⟩) ⟨v,l,b⟩
    · exact .inl ⟨trivial,Nat.zero_le _,Nat.zero_le _⟩
    change j+1 ≤ m+1 at l
    rcases (Nat.le_of_succ_le_succ l).eq_or_lt with rfl|l
    · have e' := degree_lt v (by simp)
      refine .inr (Set.mem_biUnion (show P ∈ pool j n from ⟨v.1,v.2.1,?_⟩)
        (Set.mem_image_of_mem _ (show e ∈ Set.Iio n from e'.trans_le b)))
      by_cases z : P = sky
      · rw [z];exact Nat.zero_le _
      rwa [height_tip z] at b
    exact .inl ⟨v,l,b⟩

end Addr

namespace Table
theorem some_limit (A : Table) : ∃ n, Limited A n := by
  obtain ⟨n,l⟩ := ((all_finite A).image Addr.height).bddAbove
  exact ⟨n,fun ⦃h i j⦄ v => l ⟨h,⟨i,j,v⟩,rfl⟩⟩

theorem Limited.pool {A : Table} {h : Addr} {i j m n : ℕ} (u : Limited A n)
    (l : A.n ≤ m) (b : A h i j) : h ∈ Addr.pool m n :=
  ⟨valid b,((size b).trans (lt b)).trans ((bound b).le.trans l),u b⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Addr.pool_finite
