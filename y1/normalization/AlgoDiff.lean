import AlgoMass

/-! # Finite degree bounds by forward differences -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000


abbrev Series := Nat → Int

def diff (f : Series) : Series := fun t => f (t+1) - f t

/-- Degree at most d on the finite interval 0 ≤ t < n, tested by
successive differences. Values beyond the interval play no role. -/
def Smooth : Nat → Nat → Series → Prop
  | n, 0, f => ∀ t, t+1 < n → f (t+1) = f t
  | n, d+1, f => Smooth (n-1) d (diff f)

variable {n m d k : Nat} {f g : Series}

theorem Smooth.short (h : n ≤ d+1) : Smooth n d f := by
  induction d generalizing n f with
  | zero => rw [Smooth];intro i t;omega
  | succ d ih => rw [Smooth];exact ih (by omega)

theorem Smooth.constant (n d : Nat) (c : Int) : Smooth n d (fun _ => c) := by
  induction d generalizing n c with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact ih _ (c-c)

theorem Smooth.congr (h : Smooth n d f) (s : ∀ t < n, f t = g t) : Smooth n d g := by
  induction d generalizing n f g with
  | zero =>
    rw [Smooth] at h ⊢
    intro i t
    rw [←s _ t,h _ t,s _ (by omega : i < n)]
  | succ d ih =>
    rw [Smooth] at h ⊢
    apply ih h
    intro i t
    rw [diff,diff,s (i+1) (by omega),s i (by omega)]

theorem Smooth.restrict (h : Smooth n d f) (l : m ≤ n) : Smooth m d f := by
  induction d generalizing n m f with
  | zero =>
    rw [Smooth] at h ⊢
    exact fun t a => h t (by omega)
  | succ d ih =>
    rw [Smooth] at h ⊢
    exact ih h (by omega)

theorem Smooth.up (h : Smooth n d f) : Smooth n (d+1) f := by
  induction d generalizing n f with
  | zero =>
    change ∀ t, t+1 < n → f (t+1) = f t at h
    change Smooth (n-1) 0 (diff f)
    refine (constant (n-1) 0 0).congr ?_
    intro t l
    rw [diff,h _ (by omega),sub_self]
  | succ d ih =>
    rw [Smooth] at h ⊢
    exact ih h

theorem Smooth.mono (h : Smooth n d f) (l : d ≤ k) : Smooth n k f := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.up

theorem Smooth.add (u : Smooth n d f) (v : Smooth n d g) :
    Smooth n d (fun i => f i + g i) := by
  induction d generalizing n f g with
  | zero =>
    rw [Smooth] at u v ⊢
    intro i l
    rw [u i l,v i l]
  | succ d ih =>
    rw [Smooth] at u v ⊢
    refine (ih u v).congr ?_
    intro i _
    simp only [diff];omega

theorem Smooth.sub (u : Smooth n d f) (v : Smooth n d g) :
    Smooth n d (fun i => f i - g i) := by
  induction d generalizing n f g with
  | zero =>
    rw [Smooth] at u v ⊢
    intro i l
    rw [u i l,v i l]
  | succ d ih =>
    rw [Smooth] at u v ⊢
    refine (ih u v).congr ?_
    intro i _
    simp only [diff];omega

open Finset

theorem Smooth.sum {F : Nat → Series} (h : ∀ i < m, Smooth n d (F i)) :
    Smooth n d (fun t => ∑ i ∈ range m, F i t) := by
  induction m with
  | zero =>
    simp only [range_zero,sum_empty]
    exact constant _ _ _
  | succ m ih =>
    simp only [sum_range_succ]
    exact (ih (fun i e => h i (Nat.lt_succ_of_lt e))).add (h _ (Nat.lt_succ_self _))

theorem Smooth.sumNat {F : Nat → Nat → Nat}
    (h : ∀ i < m, Smooth n d (fun t => (F i t : Int))) :
    Smooth n d (fun t => ((∑ i ∈ range m, F i t : Nat) : Int)) := by
  simp only [Nat.cast_sum]
  exact Smooth.sum (F:=fun i t => (F i t : Int)) h

end OneY.Normalization.Machine
