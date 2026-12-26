import Strength

/-! # Fixed-length numerical lexicographic comparisons -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

def digits (D : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n * D^n + digits D f n

variable {f g : Nat → Nat}

theorem digits.bound (_h : 0 < D) (u : ∀ j, j < n → f j < D) :
    digits D f n < D^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have m := ih (fun j l => u j (Nat.lt_succ_of_lt l))
    have z := Nat.mul_le_mul_right (D^n) (u n (Nat.lt_succ_self _))
    rw [Nat.succ_mul] at z
    rw [digits,pow_succ,Nat.mul_comm (D^n) D]
    omega

theorem digits.same (D : Nat) (h : ∀ j, j < n → f j = g j) :
    digits D f n = digits D g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,h _ (Nat.lt_succ_self _),ih (fun j l => h j (Nat.lt_succ_of_lt l))]

theorem digits.strict (h : 0 < D) (l : i < n) (u : ∀ j, j < n → f j < D)
    (e : f i < g i) (a : ∀ j, i < j → j < n → f j = g j) :
    digits D f n < digits D g n := by
  induction n, l using Nat.le_induction with
  | base =>
    have y := digits.bound (n:=i) (f:=f) h (fun j t => u _ (Nat.lt_succ_of_lt t))
    have z := Nat.mul_le_mul_right (D^i) e
    rw [Nat.succ_mul] at z
    rw [digits,digits];omega
  | succ n l ih =>
    rw [digits,digits,a n l (Nat.lt_succ_self _)]
    exact Nat.add_lt_add_left (ih (fun j t => u _ (Nat.lt_succ_of_lt t))
      (fun j b t => a j b (Nat.lt_succ_of_lt t))) _

end OneY.Normalization.Table
