import Mixed

/-! # Reverse column order and the first seam -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B : Table} {i j t r m n x K y : Nat}

/-- Reverse lexicographic comparison of two columns below n. A bit
present only on the right must be outweighed at a later index by a
bit present only on the left. -/
def Behind (A : Table) (j t n : Nat) : Prop :=
  ∀ ⦃k q i⦄, i < n → A k q i t → ¬ A k q i j →
    ∃ b u v, i < b ∧ b < n ∧ A u v b j ∧ ¬ A u v b t

/-- The numerical column condition (5), without choosing a coding
of the pairs (extraction level, row root). -/
def Ordered (A : Table) :=
  ∀ ⦃j t⦄, j < t → Behind A j t j

theorem Behind.self (A : Table) (j n : Nat) : Behind A j j n :=
  fun ⦃_ _ _⦄ _ e g => False.elim (g e)

theorem Behind.same (a : Behind A j t n) (s : Same B A m) (u : j < m) (w : t < m) :
    Behind B j t n := by
  intro k q i l b c
  obtain ⟨z,k',q',h,e,r,d⟩ := a l ((s w).mp b) (fun y => c ((s u).mpr y))
  exact ⟨z,k',q',h,e,(s u).mpr r,fun y => d ((s w).mp y)⟩

/-- The comparison through r may use a longer prefix. Indices between
n and m must then contribute no bit in the middle column. -/
theorem Behind.trans (b : Behind A j r n) (a : Behind A r t m) (l : n ≤ m)
    (gap : ∀ {k q i}, n ≤ i → i < m → A k q i r → A k q i t) : Behind A j t n := by
  have aux : ∀ d, ∀ i, n-i = d → i < n →
      (∃ k q, (A k q i t ∧ ¬ A k q i r) ∨ (A k q i r ∧ ¬ A k q i j)) →
      ∃ z u v, i < z ∧ z < n ∧ A u v z j ∧ ¬ A u v z t := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rintro i e h ⟨k,q,⟨g,w⟩|⟨g,w⟩⟩
      · obtain ⟨z,u,v,jz,zn,c,d'⟩ := a (Nat.lt_of_lt_of_le h l) g w
        have zn' : z < n := Nat.lt_of_not_ge (fun y => d' (gap y zn c))
        by_cases s : A u v z j
        · exact ⟨z,u,v,jz,zn',s,d'⟩
        obtain ⟨x,a',b',t',f,p,r'⟩ := ih (n-z) (by omega) z rfl zn' ⟨u,v,.inr ⟨c,s⟩⟩
        exact ⟨x,a',b',Nat.lt_trans jz t',f,p,r'⟩
      · obtain ⟨z,u,v,jz,zn,c,d'⟩ := b h g w
        by_cases s : A u v z t
        · obtain ⟨x,a',b',t',f,p,r'⟩ := ih (n-z) (by omega) z rfl zn ⟨u,v,.inl ⟨s,d'⟩⟩
          exact ⟨x,a',b',Nat.lt_trans jz t',f,p,r'⟩
        exact ⟨z,u,v,jz,zn,c,s⟩
  intro k q i h s d
  apply aux _ i rfl h
  by_cases a : A k q i r
  · exact ⟨k,q,.inr ⟨a,d⟩⟩
  · exact ⟨k,q,.inl ⟨s,a⟩⟩

theorem Ordered.part (h : Ordered A) (e : Same B A B.n) : Ordered B := by
  intro j t l k q i s b z
  exact ((h l).same e (Nat.lt_trans l (bound b)) (bound b)) s b z

theorem Ordered.trim (h : Ordered A) (n : Nat) : Ordered (A.take n) :=
  h.part ((take_same A n).restrict (Nat.min_le_left _ _))

theorem Ordered.down (h : Ordered A) (p : Peak A x K r y) : Ordered p.down := by
  intro j t l k q i s b v
  have t' := bound b
  rw [p.down_n] at t'
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t') with e|e
  case inr => exact ((h l).same p.down_same (Nat.lt_trans l e) e) s b v
  subst t
  by_cases g : j ≤ y
  · have u : Behind A j y j := by
      rcases Nat.eq_or_lt_of_le g with o|o
      · rw [o];exact .self _ _ _
      · exact h o
    have w := (p.left_iff (Nat.lt_of_lt_of_le s g)).mp b
    obtain ⟨z,k',q',e',t,e'',u'⟩ := u s w (fun z => v ((p.down_same l).mpr z))
    exact ⟨z,k',q',e',t,(p.down_same l).mpr e'',
      fun z => u' ((p.left_iff (Nat.lt_of_lt_of_le t g)).mp z)⟩
  have higher : y < j := by omega
  have miss : ∃ z k' q', y ≤ z ∧ z < j ∧ A k' q' z j ∧ ¬ p.down k' q' z x := by
    by_cases z : A K r y j
    · exact ⟨y,K,r,Nat.le_refl _,higher,z,fun e =>
        ((p.right_iff (Nat.le_refl _)).mp e).2 ⟨rfl,rfl,rfl⟩⟩
    obtain ⟨z,k',q',e',t,e'',u'⟩ := h l higher p.bit z
    exact ⟨z,k',q',Nat.le_of_lt e',t,e'',fun b =>
      u' ((p.right_iff (Nat.le_of_lt e')).mp b).1⟩
  rcases Nat.lt_or_ge i y with w|w
  · obtain ⟨z,k',q',e',t,e'',u'⟩ := miss
    exact ⟨z,k',q',Nat.lt_of_lt_of_le w e',t,(p.down_same l).mpr e'',u'⟩
  obtain ⟨z,k',q',e',t,e'',u'⟩ := h l s ((p.right_iff w).mp b).1
    (fun g => v ((p.down_same l).mpr g))
  exact ⟨z,k',q',e',t,(p.down_same l).mpr e'',fun g =>
    u' ((p.right_iff (Nat.le_trans w (Nat.le_of_lt e'))).mp g).1⟩

end OneY.Normalization.Table
