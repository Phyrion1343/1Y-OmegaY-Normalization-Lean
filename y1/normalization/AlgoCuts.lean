import AlgoDiff

/-! # Breakpoints where the set of active rows may change -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def cuts (M : Mat) (n : Nat) : List Nat :=
  (List.range n).flatMap fun i => (List.range i).flatMap fun j =>
    if M i j = ⊥ then [] else [tier (M i j),tier (M i j) + 1]

/-- The open interior contains no change in the active rows. -/
def Clear (D : List Nat) (a b : Nat) : Prop := ∀ t ∈ D, a < t → b ≤ t

theorem cut_has (l : i < n) (e : j < i) (p : M i j ≠ ⊥) :
    tier (M i j) ∈ cuts M n ∧ tier (M i j)+1 ∈ cuts M n := by
  have z : ∀ t ∈ [tier (M i j),tier (M i j)+1], t ∈ cuts M n := by
    intro t h
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr l,List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr e,by simpa only [if_neg p] using h⟩⟩
  exact ⟨z _ (by simp),z _ (by simp)⟩

theorem Clear.side (v : Clear (cuts M n) a (a+d)) (l : i < n) (e : j < i)
    (p : M i j ≠ ⊥) (z : 1 < d) : tier (M i j) < a ∨ a+d ≤ tier (M i j) := by
  obtain ⟨f,g⟩ := cut_has l e p
  have h := v _ f
  have y := v _ g
  omega

theorem Clear.range (v : Clear (cuts M n) a (a+d)) (l : i < n) (e : j < i) (z : 1 < d) :
    (∀ t < d, ∀ q, M i j < key (a+t) q) ∨
    (∀ t < d, ∀ q, key (a+t) q < M i j) := by
  rcases label_cases (M i j) with g|⟨K,r,g⟩
  · rw [g];exact .inl fun _ _ _ => bot_key
  have p : M i j ≠ ⊥ := by rw [g];exact key_bot
  have m := v.side l e p z
  rw [g,tier_key] at m
  rw [g]
  rcases m with m|m
  · left;intro t _ q;rw [key_lt];omega
  right;intro t f q;rw [key_lt];omega

theorem Clear.row (v : Clear (cuts M n) a (a+d)) (l : i < n) (z : 1 < d) (b : t < d) :
    hasRow M i (a+t) q ↔ hasRow M i a q := by
  unfold hasRow
  by_cases e : q < i
  · rcases v.range l e z with y|y
    · have p := y t b q
      have g := y 0 (by omega) q
      rw [Nat.add_zero] at g
      simp only [not_le_of_gt p,not_le_of_gt g]
    have p := (y t b q).le
    have g := (y 0 (by omega) q).le
    rw [Nat.add_zero] at g
    simp only [p,g]
  simp [e]

end OneY.Normalization.Machine
