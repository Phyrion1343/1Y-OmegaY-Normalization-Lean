import AlgoNewton

/-! # Exact interpolation and summation from sampled finite differences -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000


def samples (f : Series) : Nat → List Int
  | 0 => []
  | n+1 => f 0 :: samples (fun t => f (t+1)) n

def differences (cs : List Int) : List Int := List.zipWith (· - ·) cs.tail cs

def coefficients : Nat → List Int → List Int
  | 0, _ => []
  | _, [] => []
  | n+1, c::cs => c :: coefficients n (differences (c::cs))

theorem differences_samples (f : Series) (n : Nat) :
    differences (samples f (n+1)) = samples (diff f) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (f (0+1) - f 0) ::
        differences (samples (fun t => f (t+1)) (n+1)) =
      diff f 0 :: samples (fun t => diff f (t+1)) n
    rw [ih]
    rfl

theorem coefficients_eq (f : Series) (n : Nat) :
    coefficients n (samples f n) = jet f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [samples,coefficients,jet]
    change f 0 :: coefficients n (differences (samples f (n+1))) = _
    rw [differences_samples,ih]

def interpolate (f : Series) (n d : Nat) : List Int :=
  let m := min n (d+1)
  coefficients m (samples f m)

variable {f : Series} {n d t : Nat}

theorem eval_exact (h : Smooth n d f) (b : t < n) :
    evaluate (interpolate f n d) t 0 = f t := by
  simp only [interpolate,coefficients_eq]
  exact h.eval_min b

theorem integral_exact (h : Smooth n d f) (b : t ≤ n) :
    evaluate (interpolate f n d) t 1 = ∑ j ∈ Finset.range t, f j := by
  induction t with
  | zero => rw [eval_zero];simp
  | succ t ih =>
    rw [Finset.sum_range_succ,eval_shift,eval_exact h b,ih (Nat.le_of_succ_le b)]

end OneY.Normalization.Machine
