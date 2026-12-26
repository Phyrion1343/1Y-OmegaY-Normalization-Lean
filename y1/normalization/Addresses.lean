import Depth
import Digits

/-! # Columns indexed by external depth and internal offset -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

/-- The external path gets consecutive addresses, followed by offsets
within the interval. Indices skipped between ancestors are never used. -/
noncomputable def addr (A : Table) (i j : Nat) :=
  if j < i then A.depth j else A.depth i + (j-i)

theorem addr.lt (v : Touch A i t) (z : Touch A j t) (w : Touch A b t) (u : j < b) :
    addr A i j < addr A i b := by
  unfold addr
  have y := (ancestors_lt z w).mpr u
  split <;> split <;> try omega
  next q l => have := (ancestors_lt z v).mpr q;omega

theorem addr.inject (v : Touch A i t) (z : Touch A j t) (w : Touch A b t)
    (e : addr A i j = addr A i b) : j = b := by
  rcases Nat.lt_trichotomy j b with u|u|u
  · exact False.elim (Nat.ne_of_lt (addr.lt v z w u) e)
  · exact u
  exact False.elim (Nat.ne_of_lt (addr.lt v w z u) e.symm)

theorem addr.bound (v' : Chart A o n M) (j' : j < i+L) :
    addr A i j < n * stride n M + L + 1 := by
  unfold addr
  have := v'.depth_limit i
  have := v'.depth_limit j
  split <;> omega

theorem Same.addr (s : Same B A x) (v : i < x) (e : j < x) :
    B.addr i j = A.addr i j := by
  unfold Table.addr;rw [s.depth e,s.depth v]

theorem Ins.addr (z : Ins A B a L) (l : a ≤ i) (j : Nat) :
    B.addr (push a L i) (push a L j) = A.addr i j := by
  unfold Table.addr
  rw [z.depth i,z.depth j]
  by_cases g : j < i
  · rw [if_pos g,if_pos (push_strict a L g)]
  rw [if_neg g,if_neg (mt push_less.mp g),push_right _ l,push_right _ (by omega : a ≤ j)]
  congr 1;omega


noncomputable section
open Finset
open scoped Classical

def piece (A : Table) (D i t u r : Nat) :=
  ∃ b k q, A k q b t ∧ A.addr i b = u ∧ price A.depth (D+1) k q = r

def units (A : Table) (D M i t u : Nat) :=
  (range (M*(D+2))).filter (A.piece D i t u)

def density (A : Table) (D M i t u : Nat) := (A.units D M i t u).card

theorem mem_units : r ∈ A.units D M i t u ↔ r < M*(D+2) ∧ A.piece D i t u r := by
  simp only [units,mem_filter,mem_range]

theorem density.le (A : Table) (D M i t u : Nat) : A.density D M i t u < M*(D+2)+1 := by
  apply Nat.lt_succ_of_le
  unfold density units
  exact Nat.le_trans (card_filter_le _ _) (Nat.le_of_eq (card_range _))

theorem density.same (e : ∀ r, A.piece D i t u r ↔ B.piece D j x u r) :
    A.density D M i t u = B.density D M j x u := by
  have m : A.units D M i t u = B.units D M j x u := by
    ext r;rw [mem_units,mem_units,e r]
  exact congrArg card m

theorem Same.piece (s : Same B A x) (l : i < x) (z : t < x) :
    B.piece D i t u r ↔ A.piece D i t u r := by
  constructor
  · rintro ⟨b,k,q,g,h,y⟩
    have p := Nat.lt_trans (lt g) z
    rw [s.addr l p] at h
    unfold price at y;rw [s.depth (Nat.lt_of_le_of_lt (Table.le g) p)] at y
    exact ⟨_,_,_,(s z).mp g,h,y⟩
  rintro ⟨b,k,q,g,h,y⟩
  have p := Nat.lt_trans (lt g) z
  exact ⟨_,_,_,(s z).mpr g,by rw [s.addr l p];exact h,
    by unfold price;rw [s.depth (Nat.lt_of_le_of_lt (Table.le g) p)];exact y⟩

theorem Ins.piece (z : Ins A B a L) (l : a ≤ i) :
    B.piece D (push a L i) (push a L t) u r ↔ A.piece D i t u r := by
  constructor
  · rintro ⟨b,k,q,g,h,y⟩
    refine ⟨_,_,_,z.project_bit g,?_,?_⟩
    · rw [← z.addr l,z.free.undo g];exact h
    unfold price;rw [← z.depth,z.free.undo (root g)];exact y
  rintro ⟨b,k,q,g,h,y⟩
  exact ⟨_,_,_,z.rel.mpr g,by rw [z.addr l];exact h,by unfold price;rw [z.depth];exact y⟩
end

end OneY.Normalization.Table
