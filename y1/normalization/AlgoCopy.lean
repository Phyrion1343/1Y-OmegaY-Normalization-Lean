import AlgoLower
import Routes

/-! # Projection to a moved copy and exact filling of reference rows -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def mapRoot (f : Nat → Nat) (h : Label) : Label :=
  if h = ⊥ then ⊥ else key (tier h) (f (rootOf h))

abbrev move (a d : Nat) := mapRoot (push a d)
abbrev back (a d : Nat) := mapRoot (pull a d)

@[simp] theorem map_bot (f : Nat → Nat) : mapRoot f ⊥ = ⊥ := rfl
@[simp] theorem map_key (f : Nat → Nat) : mapRoot f (key k q) = key k (f q) := by
  simp [mapRoot]

@[simp] theorem move_bot : move a d ⊥ = ⊥ := rfl
@[simp] theorem move_key : move a d (key k q) = key k (push a d q) := map_key _

@[simp] theorem back_bot : back a d ⊥ = ⊥ := rfl
@[simp] theorem back_key : back a d (key k q) = key k (pull a d q) := map_key _

@[simp] theorem back_move (a d : Nat) (h : Label) : back a d (move a d h) = h := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · rfl
  rw [move_key,back_key,pull_push]

@[simp] theorem le_move : key k q ≤ move a d h ↔ key k (pull a d q) ≤ h := by
  rcases label_cases h with rfl|⟨J,r,rfl⟩
  · simp
  rw [move_key,key_le,key_le,pull_le_iff]

@[simp] theorem move_le_move : move a d h ≤ move a d h' ↔ h ≤ h' := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · simp
  rw [move_key,le_move,pull_push]

@[simp] theorem move_lt_move : move a d h < move a d h' ↔ h < h' := by
  rw [← not_le,move_le_move,not_le]

@[simp] theorem move_eq_move : move a d h = move a d h' ↔ h = h' := by
  rw [le_antisymm_iff,move_le_move,move_le_move,le_antisymm_iff]

theorem Reads.move_left (v : Reads A i j h) (e : i < a) : move a d h = h := by
  rcases label_cases h with rfl|⟨k,q,g⟩
  · rfl
  rw [g,move_key,push_left d (Nat.lt_of_le_of_lt (Table.le (v.get g)) e)]

theorem Reads.move_image (v : Reads A i j h) (s : Slide A B a d n) (l : j < n) :
    Reads B (push a d i) (push a d j) (move a d h) := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · rw [move_bot,reads_bot,s.path l]
    exact reads_bot.mp v
  rw [move_key,reads_key,s.edge l]
  exact reads_key.mp v

theorem row_into_gap (s : Slide A B a d n) (l : a < n) (b : B k q i (a+d)) :
    RowAt A a k (pull a d q) := by
  rcases Nat.lt_or_ge q a with e|e
  · rw [pull_left d e.le]
    exact .inr ((shift_anchor s l e).mp (Table.root b))
  exact .inl (pull_gap e (Nat.le_trans (Table.le b) (Table.lt b).le))

theorem gap_iff (v : Reads A a j h) (s : Slide A B a d n) (l : j < n) (g : a < j)
    (u : a ≤ i) (w : i < a+d) :
    B k q i (push a d j) ↔ B k q i (a+d) ∧ key k q ≤ move a d h := by
  rw [shift_middle s l g u w,le_move,v.bit]
  exact and_congr_right fun z => and_iff_right (row_into_gap s (Nat.lt_trans g l) z)

/-- Copy a column under a slide. For a source in the gap use the
reference column truncated at the moved link at the anchor. -/
def copy (M : Mat) (a d : Nat) (C : Col) : Col :=
  let h := move a d (C a)
  fun i => if a ≤ i ∧ i < a+d then min (M (a+d) i) (floor M i h)
    else move a d (C (pull a d i))

theorem copy_column (v : Column A j C) (s : Slide A B a d n) (l : j < n) (g : a < j)
    (u : Shows B M (a+d+1)) : Column B (push a d j) (copy M a d C) := by
  intro i t
  unfold copy
  by_cases h : a ≤ i ∧ i < a+d
  · rw [if_pos h]
    exact cap_read u (Nat.lt_succ_of_lt h.2) (u (Nat.lt_succ_self _) h.2)
      (gap_iff (v g) s l g h.1 h.2)
  rw [if_neg h]
  have e : push a d (pull a d i) = i := by
    rcases Nat.lt_or_ge i a with f|f
    · rw [pull_left d f.le,push_left d f]
    exact push_pull (by omega)
  have y : pull a d i < j := push_less.mp (e.trans_lt t)
  have f := (v y).move_image s l
  rwa [e] at f

end OneY.Normalization.Machine
