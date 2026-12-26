import AlgoMass

/-! # Increments, rounding and the carry formula -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

theorem part_eq (l : a ≤ b) (s : ∀ q, a ≤ q → q < b → ¬hasRow M i k q) :
    part M P i k b = part M P i k a := by
  induction l with
  | refl => rfl
  | @step b h ih =>
    rw [Nat.succ_eq_add_one,part_next,term,if_neg (s b h (Nat.lt_succ_self _)),Nat.add_zero]
    exact ih fun q t z => s q t (Nat.lt_succ_of_lt z)

theorem Weights.below (w : Weights M P n) (l : i < n) (k b : Nat) :
    P i (under M i k b) = layers M P i k + part M P i k b := by
  let F := fun q => q < b ∧ hasRow M i k q
  let j := last (i+1) F
  change P i (if j < i+1 then key k j else priorLayer i k) = _
  by_cases t : j < i+1
  · have g : F j := last_ok (P:=F) t
    have e : part M P i k b = part M P i k (j+1) := by
      apply part_eq (Nat.succ_le_of_lt g.1)
      intro q a z y
      have v : q < i+1 := Nat.lt_succ_of_le (y.elim Nat.le_of_eq (fun e => e.1.le))
      have u : q ≤ j := (last_found (P:=F) v ⟨z,y⟩).2
      omega
    rw [if_pos t,w.label l,e]
  have e : part M P i k b = part M P i k 0 := by
    apply part_eq (Nat.zero_le _)
    intro q _ z y
    have v : q < i+1 := Nat.lt_succ_of_le (y.elim Nat.le_of_eq (fun e => e.1.le))
    exact t (last_found (P:=F) v ⟨z,y⟩).1
  rw [if_neg t,w.prior l,e]
  simp [part]

theorem Weights.round (w : Weights M P n) (l : i < n) (h : Label) :
    P i (floor M i h) = P i h := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · rw [floor,if_pos rfl]
  rw [floor,if_neg key_bot,tier_key,root_key,w.below l,w.label l]

theorem Weights.cap (w : Weights M P n) (l : i < n) (h h' : Label) :
    P i (min h (floor M i h')) = P i (min h h') := by
  have f : ∀ v z, P i (min v z) = min (P i v) (P i z) := by
    intro v z
    rcases le_total v z with e|e
    · rw [min_eq_left e,min_eq_left (w.mono l e)]
    rw [min_eq_right e,min_eq_right (w.mono l e)]
  rw [f,f h h',w.round l]

theorem Weights.increment (w : Weights M P n) (l : i < n)
    (s : hasRow M i k q) :
    P i (key k q) = P i (prev M i (key k q)) + delta P i (M i) (key k q) := by
  rw [prev,tier_key,root_key,w.label l,w.below l,part_next,term,if_pos s,add_assoc]

/-- At a positive row the mass gained is exactly the old value minus
the truncated value, plus one. This is the carry in a decrement. -/
theorem Weights.step (w : Weights M P n) (l : i < n) (s : hasRow M i k q) :
    value P i (clip (M i) (key k q)) + P i (key k q) =
      value P i (M i) + P i (prev M i (key k q)) + 1 := by
  have e := w.clip_le (C:=M i) (h:=key k q) l.le
  rw [w.increment l s,delta]
  omega

theorem Weights.prev_le (w : Weights M P n) (l : i < n) (u : Shows A M n)
    (v : h < key k q) : P i h ≤ P i (prev M i (key k q)) := by
  rw [←w.round l h]
  apply w.mono l
  rcases label_cases (floor M i h) with e|⟨J,r,e⟩
  · rw [e];exact bot_le
  rw [e]
  exact (u.prev l k q).greatest ((u.floor_valid l h) e)
    (e.symm.trans_lt (lt_of_le_of_lt (u.floor_le l h) v))

theorem Weights.prev_bound (w : Weights M P n) (l : i < n) (k q : Nat) :
    k ≤ P i (prev M i (key k q)) := by
  rw [prev,tier_key,root_key,w.below l]
  exact (layers_bound _ _ _ _).trans (Nat.le_add_right _ _)

end OneY.Normalization.Machine
