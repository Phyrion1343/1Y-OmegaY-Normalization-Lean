import Brighter

/-! # A bounded comparison of the first L columns of an interval -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

/-- Read each column from the highest address and columns from left to right. -/
def radix (D M : Nat) := M*(D+2)+1
def colRadix (D M L : Nat) := (radix D M)^(D+L+1)
def space (D M L : Nat) := (colRadix D M L)^L

noncomputable def rowNumber (A : Table) (D M L i t : Nat) :=
  digits (radix D M) (A.density D M i t) (D+L+1)

noncomputable def reading (A : Table) (D M L i : Nat) :=
  digits (colRadix D M L) (fun j => A.rowNumber D M L i (i+L-j)) L

noncomputable def gauge (A : Table) (D M L i : Nat) :=
  A.depth i * space D M L + A.reading D M L i

theorem radix_pos (D M : Nat) : 0 < radix D M := Nat.succ_pos _
theorem colRadix_pos (D M L : Nat) : 0 < colRadix D M L :=
  Nat.pow_pos (radix_pos _ _)

theorem rowNumber.bound (A : Table) (D M L i t : Nat) :
    A.rowNumber D M L i t < colRadix D M L :=
  digits.bound (radix_pos _ _) fun _ _ => density.le _ _ _ _ _ _

theorem reading.bound (A : Table) (D M L i : Nat) :
    A.reading D M L i < space D M L :=
  digits.bound (colRadix_pos _ _ _) fun _ _ => rowNumber.bound _ _ _ _ _ _

theorem gauge.bound (l : A.depth i ≤ D) (M L : Nat) :
    A.gauge D M L i < (D+1)*space D M L := by
  have a := Nat.mul_le_mul_right (space D M L) l
  have b := reading.bound A D M L i
  unfold gauge;rw [Nat.succ_mul]; omega

theorem gauge.deeper (h : A.depth i < B.depth j) (D M L : Nat) :
    A.gauge D M L i < B.gauge D M L j := by
  have a := Nat.mul_le_mul_right (space D M L) h
  rw [Nat.succ_mul] at a
  have b := reading.bound A D M L i
  unfold gauge;omega

theorem Same.rowNumber (s : Same B A x) (l : i < x) (z : t < x) :
    B.rowNumber D M L i t = A.rowNumber D M L i t :=
  digits.same _ fun _ _ => density.same (fun _ => s.piece l z)

theorem Same.gauge (s : Same B A x) (l : i+L < x) :
    B.gauge D M L i = A.gauge D M L i := by
  unfold Table.gauge;rw [s.depth (by omega : i < x)]
  exact congrArg (_ + ·) (digits.same _ fun _ _ => s.rowNumber (by omega) (by omega))

theorem Ins.gauge (h : Ins A B a x) (l : a ≤ i) (D M L : Nat) :
    B.gauge D M L (push a x i) = A.gauge D M L i := by
  unfold Table.gauge;rw [h.depth]
  congr 1
  apply digits.same
  intro j b
  rw [show push a x i+L-j = push a x (i+L-j) by
    rw [push_right _ l,push_right _ (by omega : a ≤ i+L-j)];omega]
  exact digits.same _ fun _ _ => density.same (fun _ => h.piece l)


theorem Change.at_column (h : Change A B x) (c : Chart B o n M)
    (v : Touch A i x) (w : Touch B i x) (l : x ≤ i+L) :
    A.rowNumber (n*stride n M) M L i x < B.rowNumber (n*stride n M) M L i x := by
  obtain ⟨j,k,q,z,e,y,g⟩ := h.advance
  refine digits.strict (radix_pos _ _) (addr.bound c (Nat.lt_of_lt_of_le z l))
    (fun _ _ => density.le _ _ _ _ _ _) (h.old.brighter v w e y c.depth_limit (c.levels e)) ?_
  intro b u _
  exact density.same fun _ => h.old.above v w (touch e) g u

theorem Change.gauge (h : Change A B x) (c : Chart B o n M)
    (v : Touch A i x) (w : Touch B i x) (l : x ≤ i+L) :
    A.gauge (n*stride n M) M L i < B.gauge (n*stride n M) M L i := by
  unfold Table.gauge;rw [h.old.depth v.lt]
  apply Nat.add_lt_add_left
  have z := v.lt
  apply digits.strict (colRadix_pos _ _ _) (show i+L-x < L by omega)
    (fun _ _ => rowNumber.bound _ _ _ _ _ _)
  · rw [show i+L-(i+L-x) = x by omega];exact h.at_column c v w l
  intro b y _
  exact (h.old.rowNumber z (by omega : i+L-b < x)).symm

end OneY.Normalization.Table
