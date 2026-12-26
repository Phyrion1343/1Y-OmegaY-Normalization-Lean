import AlgoCache

/-! # Incremental construction of cumulative mass profiles -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

def setAt {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

@[simp] theorem set_self {α : Type} (f : Nat → α) (i : Nat) (v : α) : setAt f i v i = v :=
  if_pos rfl

theorem set_other {α : Type} (f : Nat → α) {i j : Nat} (v : α) (l : j < i) :
    setAt f i v j = f j := if_neg (Nat.ne_of_lt l)

theorem Shows.set (u : Shows A M n) (v : Column A n C) :
    Shows A (setAt M n C) (n+1) := by
  intro j l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
  · rw [set_self];exact v
  rw [set_other _ _ b];exact u b

theorem mass_congr (c : M i = N i) (p : ∀ j < i, P j = R j) (h : Label) :
    mass M P i h = mass N R i h := by
  have a : ∀ C, value P i C = value R i C := by
    intro C
    exact value_eq (fun j t => by rw [p j t])
  have t : ∀ k q, term M P i k q = term N R i k q := by
    intro k q
    simp only [term,hasRow,c,delta,a]
  have f : ∀ k b, part M P i k b = part N R i k b := by
    intro k b
    exact sum_congr rfl (fun _ _ => t _ _)
  simp only [mass,layers,f]

def addProfile (M : Mat) (P : Totals) (n : Nat) : Stored Totals :=
  ⟨setAt P n (profile M P n).get⟩

theorem Weights.add (w : Weights M P n) (s : ∀ j < n, M j = N j) :
    Weights N (addProfile N P n).get (n+1) := by
  intro i l h
  have t : ∀ j < i, P j = (addProfile N P n).get j := fun _ y =>
    (set_other P _ (Nat.lt_of_lt_of_le y (Nat.le_of_lt_succ l))).symm
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
  · simp only [addProfile,set_self,profile_eq]
    simp only [addProfile,profile_eq] at t
    exact mass_congr (M:=N) (N:=N) rfl t h
  have a : (addProfile N P n).get i = P i := set_other _ _ b
  rw [a,w b]
  exact mass_congr (s i b) t _

def profiles (M : Mat) : Nat → Stored Totals
  | 0 => ⟨fun _ _ => 0⟩
  | n+1 => addProfile M (profiles M n).get n

theorem profiles_ok (M : Mat) (n : Nat) : Weights M (profiles M n).get n := by
  induction n with
  | zero => intro i t;omega
  | succ n ih => exact ih.add (fun _ _ => rfl)

theorem exists_column (A : Table) (x : Nat) : ∃ C, Column A x C := by
  classical
  have z : ∀ i, ∃ h, Reads A i x h := by
    intro i
    by_cases h : Touch A i x
    · obtain ⟨K,r,p⟩ := h.edge
      exact ⟨_,reads_key.mpr p⟩
    exact ⟨_,reads_bot.mpr h⟩
  choose C h using z
  exact ⟨C,fun ⦃i⦄ _ => h i⟩

end OneY.Normalization.Machine
