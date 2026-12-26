import ScaleAlgoEncode

/-!
Cached column masses. Each bit contributes a unit plus the contributions of strictly higher bits at its source. Only references to earlier columns are consulted.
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
abbrev Weights := Bit → Nat

def profile (P : Weights) (C : Col) : Addr → Nat :=
  let a := (distinct C).map fun p => (p.1,P p)
  fun K => 1 + (a.map fun p => if K < p.1 then p.2 else 0).sum

def weights (M : Mat) : Nat → Weights
  | 0 => fun _ => 0
  | n+1 =>
    let P := weights M n
    let f := profile P (M n)
    fun p => if p.2 = n then f p.1 else P p

def mass (P : Weights) (C : Col) : Nat := 1 + ((distinct C).map P).sum

def satisfies (M : Mat) (n : Nat) (P : Weights) : Prop :=
  ∀ ⦃i⦄, i < n → ∀ K : Addr, P (K,i) = 1 + ∑ p ∈ (M i).toFinset with K < p.1, P p

variable {P' V' : Weights}

theorem dedup_set (C : Col) : (distinct C).toFinset = C.toFinset := by
  ext
  simp only [List.mem_toFinset,in_distinct]

theorem profile_eq (P : Weights) (C : Col) (K : Addr) :
    profile P C K = 1 + ∑ p ∈ C.toFinset with K < p.1, P p := by
  rw [Finset.sum_filter,←dedup_set,List.sum_toFinset _ (distinct_nodup _)]
  simp only [profile,List.map_map,Function.comp_def]

theorem mass_eq (P : Weights) (C : Col) :
    mass P C = 1 + ∑ p ∈ C.toFinset, P p := by
  rw [←dedup_set,List.sum_toFinset _ (distinct_nodup _)]
  rfl

theorem weights_ok (u : Shows A M n) : satisfies M n (weights M n) := by
  induction n with
  | zero => exact fun {_} l => (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    have y := ih (u.restrict (Nat.le_succ _))
    intro i l K
    have z : ∀ p ∈ (M i).toFinset, weights M (n+1) p = weights M n p := by
      rintro ⟨k,j⟩ h
      have b := Table.lt ((u l).mp (List.mem_toFinset.mp h))
      rw [weights]
      exact if_neg (show j ≠ n by omega)
    have w := Finset.sum_congr (s₁:=(M i).toFinset.filter (fun p => K < p.1))
      rfl (fun p h => z p (Finset.mem_filter.mp h).1)
    rw [w,weights]
    dsimp only
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|b
    · rw [if_pos rfl,profile_eq]
    · rw [if_neg b.ne,y b]

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.weights_ok
