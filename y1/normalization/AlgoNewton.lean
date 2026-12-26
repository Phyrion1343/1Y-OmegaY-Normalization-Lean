import AlgoDiff
import Mathlib.Data.Nat.Choose.Basic

/-! # Finite Newton interpolation and its integral -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000


/-- The multiplicative recurrence avoids induction on a huge layer
number. Its second argument is bounded by the width. -/
def chooseFast (t : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseFast t k * (t-k) / (k+1)

theorem chooseFast_eq (t k : Nat) : chooseFast t k = t.choose k := by
  induction k with
  | zero => rw [chooseFast,Nat.choose_zero_right]
  | succ k ih =>
    rw [chooseFast,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos k)]

def evaluate : List Int → Nat → Nat → Int
  | [], _, _ => 0
  | c::cs, t, k => c * chooseFast t k + evaluate cs t (k+1)

theorem eval_shift (cs : List Int) (t k : Nat) :
    evaluate cs (t+1) (k+1) = evaluate cs t (k+1) + evaluate cs t k := by
  induction cs generalizing k with
  | nil => simp [evaluate]
  | cons c cs ih =>
    simp only [evaluate,chooseFast_eq,Nat.choose_succ_succ',Nat.cast_add,mul_add,ih]
    omega

theorem eval_zero (cs : List Int) (k : Nat) : evaluate cs 0 (k+1) = 0 := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp [evaluate,chooseFast_eq,ih]

theorem eval_start (c : Int) (cs : List Int) : evaluate (c::cs) 0 0 = c := by
  rw [evaluate,eval_zero,chooseFast]
  simp

theorem eval_next (c : Int) (cs : List Int) (t : Nat) :
    evaluate (c::cs) (t+1) 0 = evaluate (c::cs) t 0 + evaluate cs t 0 := by
  rw [evaluate,evaluate,eval_shift,chooseFast,chooseFast,add_assoc]

def jet (f : Series) : Nat → List Int
  | 0 => []
  | d+1 => f 0 :: jet (diff f) d

variable {n d t : Nat} {f : Series}

theorem Smooth.evaluate (h : Smooth n d f) (b : t < n) :
    Machine.evaluate (jet f (d+1)) t 0 = f t := by
  induction d generalizing n f t with
  | zero =>
    rw [Smooth] at h
    induction t with
    | zero => rw [jet,eval_start]
    | succ t ih =>
      rw [jet,eval_next,jet,Machine.evaluate,add_zero,h t b]
      exact ih (Nat.lt_of_succ_lt b)
  | succ d ih =>
    rw [Smooth] at h
    induction t with
    | zero => rw [jet,eval_start]
    | succ t rec =>
      rw [jet,eval_next,ih h (by omega : t < n-1)]
      have a := rec (Nat.lt_of_succ_lt b)
      rw [jet] at a
      rw [a,diff];omega

theorem Smooth.eval_min (h : Smooth n d f) (b : t < n) :
    Machine.evaluate (jet f (min n (d+1))) t 0 = f t := by
  rcases Nat.le_total (d+1) n with l|l
  · rw [min_eq_right l];exact h.evaluate b
  rw [min_eq_left l]
  have v : Smooth n (n-1) f := Smooth.short (by omega)
  have e := v.evaluate b
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e

end OneY.Normalization.Machine
