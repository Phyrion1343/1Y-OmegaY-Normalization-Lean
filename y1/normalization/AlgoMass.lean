import AlgoRaise

/-! # Column values from cumulative row masses -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset


/-- Cumulative masses indexed by source column and label. -/
abbrev Totals := Nat → Label → Nat

def value (P : Totals) (n : Nat) (C : Col) : Nat :=
  1 + ∑ i ∈ range n, P i (C i)

def clip (C : Col) (h : Label) : Col := fun i => min (C i) h

def delta (P : Totals) (i : Nat) (C : Col) (h : Label) : Nat :=
  1 + (value P i C - value P i (clip C h))

def term (M : Mat) (P : Totals) (i k q : Nat) : Nat :=
  if hasRow M i k q then delta P i (M i) (key k q) else 0

def part (M : Mat) (P : Totals) (i k b : Nat) : Nat :=
  ∑ q ∈ range b, term M P i k q

def layers (M : Mat) (P : Totals) (i k : Nat) : Nat :=
  ∑ t ∈ range k, part M P i t (i+1)

def mass (M : Mat) (P : Totals) (i : Nat) (h : Label) : Nat :=
  if h = ⊥ then 0
  else layers M P i (tier h) + part M P i (tier h) (rootOf h + 1)

/-- The interface required of any implementation of the mass profiles. -/
def Weights (M : Mat) (P : Totals) (n : Nat) : Prop :=
  ∀ ⦃i⦄, i < n → ∀ h, P i h = mass M P i h

variable {P R : Totals}

theorem value_next : value P (i+1) C = value P i C + P i (C i) := by
  rw [value,value,sum_range_succ,add_assoc]

@[simp] theorem value_zero : value P 0 C = 1 := by simp [value]

theorem value_pos (P : Totals) (i : Nat) (C : Col) : 0 < value P i C := by
  unfold value;omega

theorem value_eq (z : ∀ i < n, P i (C i) = R i (D i)) : value P n C = value R n D := by
  exact congrArg (1 + ·) (sum_congr rfl fun i e => z _ (mem_range.mp e))

theorem value_col (z : ∀ i < n, C i = D i) : value P n C = value P n D :=
  value_eq fun i e => congrArg (P i) (z i e)

theorem part_next : part M P i k (q+1) = part M P i k q + term M P i k q :=
  sum_range_succ _ _

theorem layers_next : layers M P i (k+1) = layers M P i k + part M P i k (i+1) :=
  sum_range_succ _ _

theorem layers_bound (M : Mat) (P : Totals) (i k : Nat) : k ≤ layers M P i k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [layers_next,part_next,term,if_pos (show hasRow M i k i from .inl rfl),delta]
    omega

theorem part_le (l : q ≤ r) : part M P i k q ≤ part M P i k r := by
  induction l with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Nat.succ_eq_add_one,part_next]
    exact ih.trans (Nat.le_add_right _ _)

theorem part_past (l : i ≤ q) : part M P i k (q+1) = part M P i k (i+1) := by
  induction l with
  | refl => rfl
  | @step q l ih =>
    have z : ¬hasRow M i k (q+1) := fun h =>
      Nat.not_le_of_lt (Nat.lt_succ_of_le l) (h.elim Nat.le_of_eq (fun e => e.1.le))
    rw [Nat.succ_eq_add_one,part_next (q:=q+1),term,if_neg z,Nat.add_zero]
    exact ih

theorem part_limit : part M P i k q ≤ part M P i k (i+1) := by
  rcases Nat.le_total q (i+1) with l|l
  · exact part_le l
  exact (part_le (Nat.le_succ _)).trans_eq (part_past (by omega))

theorem layers_le (l : k ≤ K) : layers M P i k ≤ layers M P i K := by
  induction l with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Nat.succ_eq_add_one,layers_next]
    exact ih.trans (Nat.le_add_right _ _)

theorem Weights.trim (w : Weights M P n) (l : m ≤ n) : Weights M P m :=
  fun ⦃_⦄ i => w (Nat.lt_of_lt_of_le i l)

theorem Weights.bot (w : Weights M P n) (l : i < n) : P i ⊥ = 0 := by
  rw [w l,mass,if_pos rfl]

theorem Weights.label (w : Weights M P n) (l : i < n) (k q : Nat) :
    P i (key k q) = layers M P i k + part M P i k (q+1) := by
  rw [w l,mass,if_neg key_bot,tier_key,root_key]

theorem Weights.prior (w : Weights M P n) (l : i < n) (k : Nat) :
    P i (priorLayer i k) = layers M P i k := by
  cases k with
  | zero => rw [priorLayer,if_pos rfl,w.bot l];simp [layers]
  | succ k =>
    rw [priorLayer,if_neg (Nat.succ_ne_zero k),Nat.succ_sub_one,w.label l,layers_next]

theorem Weights.mono (w : Weights M P n) (l : i < n) (e : h ≤ h') :
    P i h ≤ P i h' := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · rw [w.bot l];exact Nat.zero_le _
  rcases label_cases h' with rfl|⟨K,r,rfl⟩
  · exact False.elim (key_not_le e)
  rw [w.label l,w.label l]
  rcases key_le.mp e with g|⟨rfl,g⟩
  · have t := layers_le (M:=M) (P:=P) (i:=i) (Nat.succ_le_of_lt g)
    rw [layers_next] at t
    exact (Nat.add_le_add_left part_limit _).trans (t.trans (Nat.le_add_right _ _))
  exact Nat.add_le_add_left (part_le (Nat.succ_le_succ g)) _

theorem Weights.value_le (w : Weights M P n) (l : i ≤ n)
    (e : ∀ j < i, C j ≤ D j) : value P i C ≤ value P i D :=
  Nat.add_le_add_left (sum_le_sum fun j t =>
    w.mono (Nat.lt_of_lt_of_le (mem_range.mp t) l) (e j (mem_range.mp t))) _

theorem Weights.clip_le (w : Weights M P n) (l : i ≤ n) :
    value P i (clip C h) ≤ value P i C := w.value_le l fun _ _ => min_le_left _ _

end OneY.Normalization.Machine
