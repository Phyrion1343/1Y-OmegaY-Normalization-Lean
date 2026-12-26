import Composition
import Peak

/-!
# One enlarged group

The image, gap and reference-row formulas characterize a slide exactly.
-/
namespace OneY.Normalization
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {y d q i j x : Nat}

namespace Table
variable {A B C : Table} {k : Nat}

abbrev Slide (A B : Table) (y d n : Nat) := Packed A B (Stretch.shift y d) n

theorem shift_stop (A : Table) (k q : Nat) (l : y ≤ i) (r : i < y+d) :
    Stop A (Stretch.shift y d) k q i ↔ A k q i (y+d) := by
  change (i = push y d (pull y d i) ∨ A k q i (push y d (pull y d i))) ↔ _
  rw [pull_gap l (Nat.le_of_lt r),push_base,or_iff_right (Nat.ne_of_lt r)]

theorem stop_outside (A : Table) (k q : Nat) (l : i < y ∨ y+d ≤ i) :
    Stop A (Stretch.shift y d) k q i := by
  apply Or.inl
  change i = push y d (pull y d i)
  rcases l with lt | le
  · rw [pull_left _ (Nat.le_of_lt lt),push_left _ lt]
  · rw [push_pull le]

theorem shift_image (h : Slide A B y d x) (l : j < x) :
    B k (push y d q) (push y d i) (push y d j) ↔ A k q i j :=
  Packed.image h l

theorem shift_same (h : Slide A B y d x) (l : y ≤ x) : Same B A y := by
  intro k q i j hj
  by_cases w : q ≤ i ∧ i < j
  · have e := shift_image (q:=q) (i:=i) (k:=k) h (Nat.lt_of_lt_of_le hj l)
    rwa [push_left d (by omega : q < y), push_left d (by omega : i < y),push_left d hj] at e
  · exact iff_of_false (fun t => w ⟨le t,lt t⟩) (fun t => w ⟨le t,lt t⟩)

theorem shift_anchor (h : Slide A B y d x) (l : y < x) (hi : i < y) :
    B k q i (y+d) ↔ A k q i y := by
  by_cases w : q ≤ i
  · have e := shift_image (q:=q) (i:=i) (k:=k) h l
    rwa [push_left d (by omega : q < y),push_left d hi,push_base] at e
  · exact iff_of_false (fun t => w (le t)) (fun t => w (le t))

theorem shift_middle (h : Slide A B y d x) (l : j < x) (u : y < j)
    (s : y ≤ i) (e : i < y+d) :
    B k q i (push y d j) ↔ B k q i (y+d) ∧ A k (pull y d q) y j := by
  have t : pull y d i = y := pull_gap s (Nat.le_of_lt e)
  have z := h (k:=k) (q:=q) (i:=i) l (show pull y d i < j by omega)
  change B k q i (push y d j) ↔ _ ∧ A k (pull y d q) (pull y d i) j at z
  rw [t,Admit,shift_stop B k q s e] at z
  rw [z]
  exact and_congr_left fun _ => ⟨And.right,fun p => ⟨by
    rcases Nat.lt_or_ge q y with a|a
    · exact stop_outside _ _ _ (.inl a)
    · exact (shift_stop _ _ _ a (Nat.lt_of_le_of_lt (le p) e)).mpr (root p),p⟩⟩

theorem shift_extra (h : Slide A B y d x) (l : j < x) (u : i < j)
    (s : y ≤ q) (e : q < y+d) :
    B k q (push y d i) (push y d j) ↔ B k q q (y+d) ∧ A k y i j := by
  let f := Stretch.shift y d
  have z := h (k:=k) (q:=q) (i:=f i) l
    (show f.dn (f i) < j by rw [f.project]; exact u)
  change B k q (f i) (f j) ↔ Admit B f k q (f i) ∧ A k (pull y d q) (f.dn (f i)) j at z
  rw [f.project,pull_gap s (Nat.le_of_lt e),Admit,and_iff_left (stop_right B f _ _ _)] at z
  change B k q (f i) (f j) ↔ _
  rw [z]
  exact and_congr_left fun _ => shift_stop _ _ _ s e

theorem slide_of_fields
    (base : ∀ {k q i j}, j < x → (B k (push y d q) (push y d i) (push y d j) ↔ A k q i j))
    (mid : ∀ {k q i j}, j < x → y < j → y ≤ i → i < y+d →
      (B k q i (push y d j) ↔ B k q i (y+d) ∧ A k (pull y d q) y j))
    (extra : ∀ {k q i j}, j < x → y < j → i < j → y ≤ q → q < y+d →
      (B k q (push y d i) (push y d j) ↔ B k q q (y+d) ∧ A k y i j)) :
    Slide A B y d x := by
  intro k q i j e h
  change pull y d i < j at h
  change B k q i (push y d j) ↔ Admit B (Stretch.shift y d) k q i ∧ A k (pull y d q) (pull y d i) j
  by_cases z : y ≤ i ∧ i < y+d
  · rw [pull_gap z.1 (Nat.le_of_lt z.2)] at h ⊢
    rw [mid e h z.1 z.2,Admit,shift_stop B k q z.1 z.2]
    exact and_congr_left fun _ => ⟨fun p => ⟨by
      rcases Nat.lt_or_ge q y with a|a
      · exact stop_outside _ _ _ (.inl a)
      · exact (shift_stop _ _ _ a (Nat.lt_of_le_of_lt (le p) z.2)).mpr (root p),p⟩,And.right⟩
  have outside : i < y ∨ y+d ≤ i := by omega
  have undo : push y d (pull y d i) = i := by
    rcases outside with a|a
    · rw [pull_left _ (Nat.le_of_lt a),push_left _ a]
    · exact push_pull a
  rw [Admit,and_iff_left (stop_outside _ _ _ outside)]
  by_cases w : y ≤ q ∧ q < y+d
  · rw [shift_stop _ _ _ w.1 w.2,pull_gap w.1 (Nat.le_of_lt w.2)]
    by_cases u : y < j
    · have g := extra (k:=k) e u h w.1 w.2
      rwa [undo] at g
    · have p : i < y := by unfold pull at h; split at h <;> omega
      exact iff_of_false (fun t => by have := le t; omega)
        (fun t => by have := le t.2; omega)
  · have out : q < y ∨ y+d ≤ q := by omega
    rw [and_iff_right (stop_outside _ _ _ out)]
    have g := base (q:=pull y d q) (i:=pull y d i) (k:=k) e
    have a : push y d (pull y d q) = q := by
      rcases out with a|a
      · rw [pull_left _ (Nat.le_of_lt a),push_left _ a]
      · exact push_pull a
    rwa [undo,a] at g

theorem initial_slide (pre : Same B A y)
    (e : ∀ {k q i}, i < y → (B k q i (y+d) ↔ A k q i y)) :
    Slide A B y d (y+1) := by
  apply slide_of_fields
  · intro k q i j l
    by_cases h : q ≤ i ∧ i < j
    · rw [push_left _ (by omega : q < y),push_left _ (by omega : i < y)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt'
      · rw [push_base]
        exact e h.2
      · rw [push_left _ lt']
        exact pre lt'
    · refine iff_of_false (fun a => h ⟨?_,?_⟩) (fun t => h ⟨le t,lt t⟩)
      · exact Nat.le_of_not_lt (fun z => Nat.not_le.mpr (push_strict _ _ z) (le a))
      · exact Nat.lt_of_not_ge (fun z => Nat.not_le.mpr (lt a) (push_mono _ _ z))
  · intro k q i j l t; omega
  · intro k q i j l t; omega

theorem extend_slide (pre : Same B A y) (yx : y < x)
    (e : ∀ {k q i}, i < y → (B k q i (y+d) ↔ A k q i y)) :
    ∃ C : Table, Same C B (y+d+1) ∧ Slide A C y d (x+1) ∧ C.n = x+d+1 := by
  obtain ⟨C,g,t,w⟩ := Packed.extend (initial_slide pre e) (show y+1 ≤ x from yx)
  have u : (Stretch.shift y d).up (y+1) = y+d+1 := by
    change push y d (y+1) = _
    rw [push_right _ (Nat.le_succ y)]; omega
  have v : (Stretch.shift y d).up x = x+d := push_right _ (Nat.le_of_lt yx)
  rw [u] at g
  rw [v] at w
  exact ⟨C,g,t,w⟩

theorem slide_same (b : Slide A B y d (x+1)) (c : Slide A C y d (x+1))
    (yx : y < x) (s : Same B C (y+d+1)) : Same B C (x+d+1) := by
  let f := Stretch.shift y d
  have eq (j : Nat) (l : y < j) : f j = j+d := push_right _ (Nat.le_of_lt l)
  have eq1 : f (y+1) = y+d+1 := by rw [eq _ (by omega)]; omega
  have g : Same B C (f (y+1)) := by rwa [eq1]
  have t := Packed.same_finish b c g (by
    intro j l _
    change f j = f (y+1)+_
    rw [eq _ l,eq1]; omega) (by
      intro i l
      rw [eq1] at l
      exact Nat.lt_succ_of_le (f.adj.mpr
        (show i ≤ push y d y by rw [push_base]; omega))) (by omega)
  change Same B C (f (y+1)+(x+1-(y+1))) at t
  rwa [show f (y+1)+(x+1-(y+1)) = x+d+1 by rw [eq1]; omega] at t

end Table
end OneY.Normalization
