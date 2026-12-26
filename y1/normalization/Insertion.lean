import RebaseStep
import Virtual

/-! # Independent insertions and deletion of unused columns -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C D V W : Table} {k q i j m n d x y K g : Nat}

/-- No column after the gap has an ancestor in the gap. -/
def Free (B : Table) (m d : Nat) : Prop :=
  ∀ ⦃k q i j⦄, m ≤ i → i < m+d → m+d ≤ j → ¬ B k q i j

/-- Insert d columns at the cut m. No dependence on the inserted material. -/
structure Ins (A B : Table) (m d : Nat) : Prop where
  size : m ≤ A.n
  width : B.n = A.n+d
  image : ∀ ⦃k q i j⦄, j < A.n →
    (B k (push m d q) (push m d i) (push m d j) ↔ A k q i j)
  free : Free B m d

theorem push_inj (m d : Nat) : push m d i = push m d j ↔ i = j :=
  ⟨fun e => (Stretch.shift m d).injective e, congrArg _⟩

theorem push_out (m d i : Nat) : push m d i < m ∨ m+d ≤ push m d i := by
  unfold push; split <;> omega

theorem Free.out (h : Free B m d) (a : B k q i (push m d j)) :
    i < m ∨ m+d ≤ i := by
  rcases push_out m d j with l|l
  · exact .inl (Nat.lt_trans (lt a) l)
  · by_cases z : i < m ∨ m+d ≤ i
    · exact z
    · exact False.elim (h (by omega) (by omega) l a)

theorem Free.undo (h : Free B m d) (a : B k q i (push m d j)) :
    push m d (pull m d i) = i := by
  rcases h.out a with l|l
  · rw [pull_left _ (Nat.le_of_lt l),push_left _ l]
  · exact push_pull l

/-- Every strictly increasing subselection of a table is itself a table. -/
def selectCols (B : Table) (f : Stretch) (n : Nat) : Table where
  n := n
  bit := fun k q i j => j < n ∧ B k (f q) (f i) (f j)
  width := fun h => h.1
  fits := by
    intro j
    have thin : ∀ {k q i}, B k (f q) (f i) (f j) → i < j :=
      fun e => Nat.lt_of_not_ge (fun t => Nat.not_le.mpr (lt e) (f.mono t))
    obtain ⟨u,hu⟩ := (B.fits (f j)).finite
    refine ⟨fun a => ⟨f.reflects (le a.2),thin a.2⟩,?_,?_,?_,?_,?_,u,fun a => hu a.2⟩
    · exact fun a l => ⟨Nat.lt_trans (thin a.2) a.1,source a.2 (f.strict l)⟩
    · exact fun a b l => ⟨Nat.lt_trans (thin b.2) b.1,prior a.2 b.2 (f.strict l)⟩
    · intro k q i t a l
      exact ⟨fun e => ⟨Nat.lt_trans (thin a.2) a.1,(branch a.2 (f.strict l)).mp e.2⟩,
        fun e => ⟨a.1,(branch a.2 (f.strict l)).mpr e.2⟩⟩
    · exact fun a b => ⟨a.1,refine a.2 b.2⟩
    · exact fun a l => ⟨a.1,layer a.2 l⟩

theorem Free.omit (h : Free B m d) (l : m+d ≤ B.n) :
    ∃ A, Ins A B m d := by
  refine ⟨selectCols B (Stretch.shift m d) (B.n-d),?_,?_,?_,h⟩
  · change m ≤ B.n-d; omega
  · change B.n = B.n-d+d; omega
  · intro k q i j a
    exact (and_iff_right a).symm

namespace Ins

theorem slide (h : Ins A B m d) : Slide A B m d A.n := by
  apply slide_of_fields (fun l => h.image l)
  · intro k q i j _ u a b
    rw [push_right _ (Nat.le_of_lt u)]
    exact iff_of_false (h.free a b (by omega)) (fun e => h.free a b (Nat.le_refl _) e.1)
  · intro k q i j _ u _ a b
    rw [push_right _ (Nat.le_of_lt u)]
    exact iff_of_false (fun e => h.free a b (by omega) (root e)) (fun e => h.free a b (Nat.le_refl _) e.1)

theorem same (h : Ins A B m d) : Same B A m := shift_same h.slide h.size

theorem rebase (h : Ins A B m d) : Rebase A B (Stretch.shift m d) m := by
  refine ⟨h.size,h.width.trans (push_right _ h.size).symm,Stretch.linear_shift _ _,h.slide,?_⟩
  intro k q i j a e
  change B k q i (push m d j) at e
  have b := lt e
  rw [← h.free.undo e] at b
  exact Nat.lt_of_not_ge (fun r => Nat.not_le.mpr b (push_mono _ _ r))

theorem of_rebase (h : Rebase A B (Stretch.shift m d) m) : Ins A B m d := by
  refine ⟨h.size,h.width.trans (push_right _ h.size),fun ⦃_ _ _ _⦄ l => shift_image h.packed l,?_⟩
  intro k q i j a b c e
  have j' : m ≤ j-d := by omega
  rw [show j = push m d (j-d) by rw [push_right _ j']; omega] at e
  have g := h.early j' e (by change i < push m d m; rw [push_base]; omega)
  change pull m d i < m at g
  rw [pull_gap a (Nat.le_of_lt b)] at g
  omega

theorem id (a : m ≤ A.n) : Ins A A m 0 :=
  ⟨a,by omega,fun ⦃_ _ _ _⦄ _ => by simp,fun ⦃_ _ _ _⦄ _ _ => by omega⟩

theorem build (pre : Same B A m) (w : m+d ≤ B.n) (l : m ≤ A.n) :
    ∃ C, Ins A C m d ∧ Same C B (m+d) := by
  have a : Slide A B m d m := by
    apply slide_of_fields
    · intro k q i j t
      by_cases z : q ≤ i ∧ i < j
      · rw [push_left d (by omega : q < m),push_left d (by omega : i < m),push_left _ t]
        exact pre t
      · refine iff_of_false (fun e => z ⟨?_,?_⟩) (fun e => z ⟨le e,lt e⟩)
        · exact (Stretch.shift m d).reflects (le e)
        · exact Nat.lt_of_not_ge (fun r => Nat.not_le.mpr (lt e) (push_mono _ _ r))
    · intro k q i j h u; omega
    · intro k q i j h u; omega
  have e : (Stretch.shift m d).up m = m+d := push_base _ _
  obtain ⟨C,h,t⟩ := Rebase.build (by rwa [e]) a (Stretch.linear_shift _ _) l
  rw [e] at t
  exact ⟨C,of_rebase h,t⟩

theorem trim (h : Ins A B m d) (l : m ≤ n) (w : n ≤ A.n) :
    Ins (A.take n) (B.take (n+d)) m d := by
  have t := of_rebase (h.rebase.trim l w)
  rwa [show (Stretch.shift m d).up n = n+d from push_right _ l] at t

theorem cmp (h : Ins A B m d) (g : Ins C D m d) (a : Same B D (m+d))
    (b : Same A C n) (l : m ≤ n) : Same B D (n+d) := by
  have t : (Stretch.shift m d).up m = m+d := push_base _ _
  have u : (Stretch.shift m d).up n = n+d := push_right _ l
  rw [← u]
  exact h.rebase.same_tail g.rebase (by rwa [t]) b l

end Ins

namespace Ins
theorem peak (h : Ins A B m d) (l : m ≤ x) (p : Peak A x K g y) :
    Peak B (x+d) K (push m d g) (push m d y) := by
  have z := h.rebase.peak l p
  rwa [show (Stretch.shift m d).up x = x+d from push_right _ l] at z

theorem blank (h : Ins A B m d) (l : m ≤ x) (p : Blank A x) : Blank B (x+d) := by
  intro k q i a
  rw [← push_right d l] at a
  exact p ((h.rebase.rel l).mp a).2

theorem down (h : Ins A B m d) (l : m ≤ x) (p : Peak A x K g y) :
    Ins p.down (h.peak l p).down m d := by
  have z := h.peak l p
  have wx : x < A.n := bound p.bit
  refine ⟨by rw [p.down_n]; omega,by rw [p.down_n,z.down_n]; omega,?_,?_⟩
  · intro k q i j t
    rw [p.down_n] at t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with e|a
    · subst j
      have im : B k (push m d q) (push m d i) (x+d) ↔ A k q i x := by
        rw [← push_right d l]; exact h.image wx
      rw [push_right _ l]
      rcases Nat.lt_or_ge i y with u|u
      · rw [z.left_iff (push_strict m d u),p.left_iff u]
        exact h.image (Nat.lt_trans p.left wx)
      · rw [z.right_iff (push_mono m d u),p.right_iff u,im,push_inj,push_inj]
    · have u := push_strict m d a
      rw [push_right d l] at u
      rw [z.down_same u,p.down_same a]
      exact h.image (Nat.lt_trans a wx)
  · intro k q i j a b c e
    have t := bound e
    rw [z.down_n] at t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with r|r
    · subst j
      rcases Nat.lt_or_ge i (push m d y) with u|u
      · have w := push_out m d y
        exact h.free a b (by omega) ((z.left_iff u).mp e)
      · exact h.free a b c ((z.right_iff u).mp e).1
    · exact h.free a b c ((z.down_same r).mp e)

end Ins

end OneY.Normalization.Table
