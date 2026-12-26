import AlgoStrip

/-! # Recovering the full projection from its first exceptional row -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {p : Peak F x K r y}

theorem stopped_peak (u : Shows X M (x+d+1)) (v : Shows F M x) (t : Slice p X B Y a d)
    (f : Miss X a d x K r y) :
    stops M a d x y ∧
      (if inGap a d (sample M a d x y) then restore M a d x y
        else nextKey M y (restore M a d x y)) = key K r := by
  rcases eq_or_lt_of_le (sample_lower u v t) with e|e
  case inr =>
    obtain ⟨b,z,w⟩ := strip_sample u v t f e
    exact ⟨⟨b,.inl z⟩,by rw [if_pos z,w]⟩
  obtain ⟨rfl,b⟩ := strip_limit u v t f e.symm
  have z := t.low_hit b
  have l := t.cut
  have h : y < x+d := Nat.lt_of_lt_of_le l (Nat.le_add_right _ _)
  have s : sample M y d x y < key K r := by
    rw [←e,←not_le,le_move,pull_left d p.root_le]
    exact not_le_of_gt (v.prev p.left K r).lt
  have w := (u (Nat.lt_succ_self _) h).high z
  have g := lt_of_le_of_lt (u.floor_le (Nat.lt_succ_of_lt h) _) s
  have no : ¬inGap y d (sample M y d x y) := by rw [←e];exact moved_out
  refine ⟨⟨le_rfl,.inr ⟨rfl,y,Nat.lt_add_of_pos_right t.pos,le_rfl,g.trans_le w⟩⟩,?_⟩
  rw [if_neg no,restore,←e,back_move,v.next_prev p.left (at_row p.bit)]

theorem projected (u : Shows X M (x+d+1)) (v : Shows F M x) (t : Slice p X B Y a d) :
    Column F x (project M a d x) := by
  by_cases f : Miss X a d x K r y
  case neg => exact full_project u t.cut (t.exact_hit (Classical.byContradiction f))
  obtain ⟨c,b⟩ := stopped_peak u v t f
  obtain ⟨C,g⟩ := exists_column F x
  have z : last x (stops M a d x) = y := by
    apply last_eq p.left c
    rintro j l w ⟨_,h|h⟩
    · rw [right_sample u t l w (g w)] at h
      exact moved_out h
    have := c.1
    have := h.1
    omega
  unfold project
  simp only [z,if_pos p.left,b]
  apply lead_column p v
  intro i l w
  rw [restore,right_sample u t l w (g w),back_move]
  exact g w

/-- Retain a complete seam precisely when decrementing the old
last column still leaves a strict excess over the projected floor. -/
def seam (M : Mat) (a d x : Nat) (C : Col) :=
  cmp (copy M a d (lower M x C)) (lower M (x+d) (M (x+d))) (x+d) ≠ .eq

instance (M : Mat) (a d x : Nat) (C : Col) : Decidable (seam M a d x C) := by
  unfold seam;infer_instance

theorem seam_iff (u : Shows X M (x+d+1)) (v : Shows F M x) (t : Slice p X B Y a d)
    (z : Peak X (x+d) J q b) (l : B.n = x+d+1) (c : Column F x C) :
    seam M a d x C ↔ z.down ≠ B := by
  have h := t.cut
  have g := copy_column (lower_column v c p) t.floor (Nat.lt_succ_self _) h
    (u.change (t.start.restrict (show a+d+1 ≤ x+d by omega)) (by omega))
  rw [push_right _ h.le] at g
  have f := lower_column (u.trim (Nat.le_succ _)) (u (Nat.lt_succ_self _)) z
  have s := t.start.trans z.down_same.symm
  unfold seam
  apply not_congr
  rw [(cmp_iff g f s le_rfl le_rfl).1]
  exact ⟨fun y => (y.eq s l z.down_n).symm,fun y => by rw [y];exact fun ⦃_ _ _⦄ _ => Iff.rfl⟩

#print axioms projected

end OneY.Normalization.Machine
