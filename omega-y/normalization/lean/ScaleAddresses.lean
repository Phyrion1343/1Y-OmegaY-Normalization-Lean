import ScaleFanSize

/-!
Fixed-radix comparison and the external ancestor path, encoded at consecutive depths.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat} {K J H P : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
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
  rw [if_neg g,if_neg (mt push_less.mp g),push_right l,push_right (by omega : a ≤ j)]
  congr 1;omega


noncomputable section
open Finset
open scoped Classical
def piece (A : Table) (i t u : Nat) (P : Addr) :=
  ∃ b k, A k b t ∧ A.addr i b = u ∧ k.map A.depth = P

def units (A : Table) (D M i t u : Nat) :=
  (Addr.pool_finite (D+1) M).toFinset.filter (A.piece i t u)

def density (A : Table) (D M i t u : Nat) := (A.units D M i t u).card

theorem mem_units : P ∈ A.units D M i t u ↔ P ∈ Addr.pool (D+1) M ∧ A.piece i t u P := by
  simp only [units,mem_filter,Set.Finite.mem_toFinset]

theorem density.le (A : Table) (D M i t u : Nat) : A.density D M i t u < stride (D+1) M :=
  Nat.lt_succ_of_le (card_filter_le _ _)

theorem density.same (e : ∀ r, A.piece i t u r ↔ B.piece j x u r) :
    A.density D M i t u = B.density D M j x u := by
  have m : A.units D M i t u = B.units D M j x u := by
    ext r;rw [mem_units,mem_units,e r]
  exact congrArg card m

theorem Same.depth_map (s : Same B A x) (v : K.Valid) (l : K.size ≤ x) :
    K.map B.depth = K.map A.depth :=
  Addr.map_congr v (fun _ y => s.depth (y.trans_le l))

theorem Same.piece (s : Same B A x) (l : i < x) (z : t < x) :
    B.piece i t u P ↔ A.piece i t u P := by
  constructor
  · rintro ⟨b,k,g,h,y⟩
    have p := Nat.lt_trans (lt g) z
    rw [s.addr l p] at h
    rw [s.depth_map (valid g) ((size g).trans p)] at y
    exact ⟨_,_,(s z).mp g,h,y⟩
  rintro ⟨b,k,g,h,y⟩
  have p := Nat.lt_trans (lt g) z
  exact ⟨_,_,(s z).mpr g,by rw [s.addr l p];exact h,
    by rw [s.depth_map (valid g) ((size g).trans p)];exact y⟩

theorem Ins.piece (z : Ins A B a L) (l : a ≤ i) :
    B.piece (push a L i) (push a L t) u P ↔ A.piece i t u P := by
  have y : B.depth ∘ push a L = A.depth := funext z.depth
  constructor
  · rintro ⟨b,k,g,h,p⟩
    obtain ⟨_,_,rfl,rfl,v⟩ := z.old g
    rw [Addr.map_map,y] at p
    exact ⟨_,_,v,by rwa [z.addr l] at h,p⟩
  rintro ⟨b,k,g,h,p⟩
  exact ⟨_,_,z.rel.mpr g,by rw [z.addr l];exact h,by rwa [Addr.map_map,y]⟩
end

end Table

end OmegaY.Normalization.Scale
