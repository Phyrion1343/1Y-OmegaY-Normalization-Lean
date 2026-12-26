import Bridge

/-! # Extending an embedding of the anchor through a moved prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {a d e : Nat}

/-- Use one injection up to and including the anchor and the given offset
on the new block after it. -/
def glued (h : Nat → Nat) (a d e i : Nat) := if i ≤ a+d then h i else i-d+e

theorem glue_tail {h : Nat → Nat}
    (link : h (a+d) = a+e) (pre : ∀ i, i < a → h i = i)
    (inc : ∀ {i j}, i < j → j ≤ a+d → h i < h j)
    (bits : Carries X Y h (a+d+1))
    (left : Slide A X a d A.n) (right : Slide B Y a e A.n)
    (same : Same A B A.n) (wx : X.n = A.n+d) (wy : A.n+e ≤ Y.n)
    (pos : a < A.n) : Into X Y := by
  let F := glued h a d e
  have old : ∀ {i}, i ≤ a+d → F i = h i := fun l => if_pos l
  have last : ∀ {i}, a+d < i → F i = i-d+e := fun l => if_neg (Nat.not_le.mpr l)
  have low : ∀ {i}, i ≤ a+d → h i ≤ a+e := by
    intro i t
    rcases Nat.eq_or_lt_of_le t with rfl|l
    · exact Nat.le_of_eq link
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (inc l (Nat.le_refl _)) link)
  have strict : ∀ {i j}, i < j → F i < F j := by
    intro i j t
    rcases Nat.lt_or_ge (a+d) j with v|v
    · rw [last v]
      rcases Nat.lt_or_ge (a+d) i with u|u
      · rw [last u]; omega
      · rw [old u]; have := low u; omega
    · rw [old v,old (by omega : i ≤ a+d)]; exact inc t v
  have fixed : ∀ {i}, i < a → F i = i := fun t => (old (by omega)).trans (pre _ t)
  have middle : ∀ {i}, a ≤ i → i < a+d → a ≤ F i ∧ F i < a+e := by
    intro i s t
    have u : F (a+d) = a+e := (old (Nat.le_refl _)).trans link
    have g := strict t
    have b : a ≤ F i := Nat.le_of_not_gt (fun v => by
      have r := strict (by omega : F i < i)
      rw [fixed v] at r
      omega)
    omega
  have move (i : Nat) : F (push a d i) = push a e i := by
    rcases Nat.lt_or_ge i a with l|l
    · rw [push_left _ l,push_left _ l,fixed l]
    rcases Nat.eq_or_lt_of_le l with rfl|r
    · rw [push_base,push_base,old (Nat.le_refl _),link]
    · rw [push_right _ l,push_right _ l,last (by omega : a+d < i+d)]; omega
  have pull_eq (i : Nat) : pull a e (F i) = pull a d i := by
    rcases Nat.lt_or_ge i a with l|l
    · rw [fixed l,pull_left _ (Nat.le_of_lt l),pull_left _ (Nat.le_of_lt l)]
    rcases Nat.lt_or_ge i (a+d) with r|r
    · obtain ⟨z,w⟩ := middle l r
      rw [pull_gap z (Nat.le_of_lt w),pull_gap l (Nat.le_of_lt r)]
    · have w := move (pull a d i)
      rw [push_pull r] at w
      rw [w,pull_push]
  have stop : ∀ {k q i}, Stop X (Stretch.shift a d) k q i →
      Stop Y (Stretch.shift a e) k (F q) (F i) := by
    intro k q i g
    by_cases u : a ≤ i ∧ i < a+d
    · have v := (shift_stop _ _ _ u.1 u.2).mp g
      have w := bits (Nat.lt_succ_self _) v
      rw [link] at w
      obtain ⟨l,r⟩ := middle u.1 u.2
      rw [shift_stop _ _ _ l r,old (Nat.le_of_lt u.2),old (Nat.le_trans (le v) (Nat.le_of_lt u.2))]
      exact w
    · apply stop_outside
      rcases Nat.lt_or_ge i a with l|l
      · exact .inl (by rwa [fixed l])
      · have r : a+d ≤ i := by omega
        have w := move (pull a d i)
        rw [push_pull r] at w
        right; rw [w,push_right _ (pull_after l _)]; have := pull_after l d; omega
  refine ⟨F,⟨?_,fun t _ => strict t,?_⟩⟩
  · intro i g
    rcases Nat.lt_or_ge (a+d) i with l|l
    · rw [last l]; omega
    · rw [old l]; have := low l; omega
  · intro k q i j t v
    rcases Nat.lt_or_ge (a+d) j with l|l
    · have w := lt v
      have z : pull a d i < j-d := by unfold pull; split <;> omega
      have g : j-d < A.n := by omega
      have e0 : j = push a d (j-d) := by rw [push_right _ (by omega : a ≤ j-d)]; omega
      rw [e0] at v ⊢
      obtain ⟨⟨a',b'⟩,c⟩ := (left g z).mp v
      rw [move]
      have ri : pull a e (F i) < j-d := by rw [pull_eq]; exact z
      apply (right g ri).mpr
      refine ⟨⟨stop a',stop b'⟩,?_⟩
      change B k (pull a e (F q)) (pull a e (F i)) (j-d)
      rw [pull_eq,pull_eq]
      exact (same g).mp c
    · have r := Nat.le_trans (Nat.le_of_lt (lt v)) l
      rw [old l,old r,old (Nat.le_trans (le v) r)]
      exact bits (Nat.lt_succ_of_le l) v

end OneY.Normalization.Table
