import AlgoProfiles
import AlgoPredict

/-! # Direct projection and detection of reference rows -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

/-- A row root in the new reference strip has to be rounded up to
the old anchor. An absent edge has no root. -/
def inGap (a d : Nat) (h : Label) :=
  h ≠ ⊥ ∧ a ≤ rootOf h ∧ rootOf h < a+d

instance (a d : Nat) (h : Label) : Decidable (inGap a d h) := by
  unfold inGap;infer_instance

def sample (M : Mat) (a d x j : Nat) := M (x+d) (push a d j)

def stops (M : Mat) (a d x j : Nat) :=
  a ≤ j ∧ (inGap a d (sample M a d x j) ∨
    j = a ∧ ∃ i < a+d, a ≤ i ∧ floor M i (sample M a d x j) < M (x+d) i)

instance (M : Mat) (a d x j : Nat) : Decidable (stops M a d x j) := by
  unfold stops;infer_instance

def restore (M : Mat) (a d x : Nat) : Col :=
  fun j => back a d (sample M a d x j)

def project (M : Mat) (a d x : Nat) : Col :=
  let C := restore M a d x
  let j := last x (stops M a d x)
  if j < x then
    let h := if inGap a d (sample M a d x j) then C j else nextKey M j (C j)
    lead M j h C
  else C

theorem moved_out : ¬inGap a d (move a d h) := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · exact fun z => z.1 rfl
  rw [move_key]
  rintro ⟨_,g,b⟩
  rw [root_key] at g b
  rcases Nat.lt_or_ge q a with t|t
  · rw [push_left d t] at g;omega
  rw [push_right d t] at b;omega

theorem sample_read (u : Shows X M (x+d+1)) (l : a < x) (b : j < x) :
    Reads X (push a d j) (x+d) (sample M a d x j) :=
  u (Nat.lt_succ_self _) (by
    have h := push_strict a d b
    rwa [push_right _ l.le] at h)

theorem sample_eq (u : Shows X M (x+d+1)) (l : a < x) (b : j < x)
    (v : Reads F j x h) (s : Slide F X a d (x+1)) :
    sample M a d x j = move a d h := by
  have e := v.move_image s (Nat.lt_succ_self x)
  rw [push_right _ l.le] at e
  exact (sample_read u l b).eq e

theorem can_restore (u : Shows X M (x+d+1)) (l : a < x)
    (s : Slide F X a d (x+1)) : Column F x (restore M a d x) := by
  intro j b
  obtain ⟨C,g⟩ := exists_column F x
  rw [restore,sample_eq u l b (g b) s,back_move]
  exact g b

theorem full_no_stop (u : Shows X M (x+d+1)) (l : a < x)
    (s : Slide F X a d (x+1)) (b : j < x) : ¬stops M a d x j := by
  obtain ⟨C,g⟩ := exists_column F x
  rintro ⟨_,z|⟨rfl,i,w,h,t⟩⟩
  · rw [sample_eq u l b (g b) s] at z
    exact moved_out z
  have y := copy_column g s (Nat.lt_succ_self x) l
    (u.trim (Nat.succ_le_succ (Nat.add_le_add_right l.le d)))
  rw [push_right _ l.le] at y
  have f := (u (Nat.lt_succ_self (x+d)) (Nat.lt_trans w (Nat.add_lt_add_right l d))).eq
    (y (Nat.lt_trans w (Nat.add_lt_add_right l d)))
  simp only [sample_eq u l b (g b) s,f,copy,if_pos (And.intro h w)] at t
  exact not_lt_of_ge (min_le_right _ _) t

theorem full_project (u : Shows X M (x+d+1)) (l : a < x)
    (s : Slide F X a d (x+1)) : Column F x (project M a d x) := by
  have z := last_miss (P:=stops M a d x) (n:=x) (fun _ b => full_no_stop u l s b)
  simp only [project,z,if_neg (Nat.lt_irrefl x)]
  exact can_restore u l s

end OneY.Normalization.Machine
