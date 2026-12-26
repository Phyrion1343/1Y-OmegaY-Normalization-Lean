import OrderCols

/-! # Comparing the rightmost difference of two columns -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C : Table} {j t u m n k q i x y K r : Nat}

/-- The first n components agree. -/
def Match (A : Table) (j : Nat) (B : Table) (t n : Nat) :=
  ∀ ⦃k q i⦄, i < n → (A k q i j ↔ B k q i t)

/-- At the rightmost differing component the right column has a bit
that the left column does not have. -/
def Short (A : Table) (j : Nat) (B : Table) (t n : Nat) :=
  ∃ i k q, i < n ∧ B k q i t ∧ ¬ A k q i j ∧
    ∀ ⦃b p v⦄, i < v → v < n → (A b p v j ↔ B b p v t)

theorem Match.symm (h : Match A j B t n) : Match B t A j n :=
  fun ⦃_ _ _⦄ e => (h e).symm

theorem Match.all (h : Match A x B x x) : ∀ {k q i}, A k q i x ↔ B k q i x :=
  fun {_ _ _} => ⟨fun z => (h (lt z)).mp z,fun z => (h (lt z)).mpr z⟩

theorem Match.eq (h : Match A x B x x) (s : Same A B x)
    (a : A.n = x+1) (b : B.n = x+1) : A = B := column_ext s a b h.all

theorem compare_cols (A : Table) (j : Nat) (B : Table) (t n : Nat) :
    Match A j B t n ∨ Short A j B t n ∨ Short B t A j n := by
  induction n with
  | zero => exact .inl (fun ⦃_ _ _⦄ a => False.elim (Nat.not_lt_zero _ a))
  | succ n ih =>
    by_cases r : ∀ {k q}, A k q n j ↔ B k q n t
    · rcases ih with h|⟨i,k,q,l,b,a,c⟩|⟨i,k,q,l,b,a,c⟩
      · left
        intro k q i a
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with e|e
        · rw [e]; exact r
        · exact h e
      · refine .inr (.inl ⟨i,k,q,by omega,b,a,?_⟩)
        intro u p v g w
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with e|e
        · rw [e]; exact r
        · exact c g e
      · refine .inr (.inr ⟨i,k,q,by omega,b,a,?_⟩)
        intro u p v g w
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with e|e
        · rw [e]; exact r.symm
        · exact c g e
    right
    apply Classical.byContradiction
    intro h
    exact r fun {_ _} => ⟨fun a => Classical.byContradiction fun b =>
      h (.inr ⟨n,_,_,Nat.lt_succ_self _,a,b,fun ⦃_ _ _⦄ u v => by omega⟩),
      fun b => Classical.byContradiction fun a =>
      h (.inl ⟨n,_,_,Nat.lt_succ_self _,b,a,fun ⦃_ _ _⦄ u v => by omega⟩)⟩

/-- Row availability at a fixed endpoint depends only on its own
column. Thus even if the two later columns differ, their sets of bits
at that endpoint are nested. -/
theorem bit_below (s : Same A B n) (l : i < n)
    (h : A k q i j) (v : B K r i t) (z : k < K ∨ k = K ∧ q ≤ r) :
    B k q i t := by
  rcases z with b|⟨rfl,b⟩
  · have g := layer v b
    rcases Nat.eq_or_lt_of_le (le h) with e|e
    · rwa [e]
    exact refine g ((s l).mp (source h e))
  rcases Nat.eq_or_lt_of_le b with e|e
  · rwa [e]
  have a := (s l).mp (source h (Nat.lt_of_lt_of_le e (le v)))
  rcases Nat.eq_or_lt_of_le (le v) with f|f
  · exact refine v (by rwa [f])
  exact refine v (prior a (source v f) e)

theorem nested_bits (s : Same A B n) (l : i < n)
    (h : A k q i j) (v : B K r i t) (z : ¬ B k q i t) :
    A K r i j := by
  by_cases b : k < K ∨ k = K ∧ q ≤ r
  · exact False.elim (z (bit_below s l h v b))
  exact bit_below s.symm l v h (by omega)

theorem Short.asymm (h : Short A j B t n) (s : Same A B n) :
    ¬ Short B t A j n := by
  obtain ⟨i,k,q,l,b,a,c⟩ := h
  rintro ⟨v,K,r,w,g,f,e⟩
  rcases Nat.lt_trichotomy i v with u|u|u
  · exact f ((c u w).mp g)
  · subst v;exact a (nested_bits s l g b f)
  · exact a ((e u l).mp b)

theorem Short.trans (h : Short A j B t n) (u : Short B t C x n) (s : Same A B n) :
    Short A j C x n := by
  obtain ⟨i,k,q,l,b,a,c⟩ := h
  obtain ⟨v,K,r,w,g,f,e⟩ := u
  rcases Nat.lt_trichotomy i v with z|z|z
  · exact ⟨v,K,r,w,g,fun h' => f ((c z w).mp h'),
      fun ⦃_ _ _⦄ l' r' => (c (Nat.lt_trans z l') r').trans (e l' r')⟩
  · subst v;exact ⟨i,K,r,l,g,fun h' => a (nested_bits s l h' b f),
      fun ⦃_ _ _⦄ l' r' => (c l' r').trans (e l' r')⟩
  exact ⟨i,k,q,l,(e z l).mp b,a,
    fun ⦃_ _ _⦄ l' r' => (c l' r').trans (e (Nat.lt_trans z l') r')⟩

theorem Behind.blocks (h : Behind A j t n) : ¬ Short A j A t n := by
  rintro ⟨i,k,q,l,b,a,c⟩
  obtain ⟨v,u,p,z,w,g,f⟩ := h l b a
  exact f ((c z w).mp g)

theorem Short.miss (h : Short A j B t n) : ¬ Match A j B t n := by
  obtain ⟨_,_,_,l,b,a,_⟩ := h
  exact fun z => a ((z l).mpr b)

theorem Peak.short (p : Peak A x K r y) : Short p.down x A x x := by
  refine ⟨y,K,r,p.left,p.bit,fun a =>
    ((p.right_iff (Nat.le_refl _)).mp a).2 ⟨rfl,rfl,rfl⟩,?_⟩
  intro b v i l _
  rw [p.right_iff (Nat.le_of_lt l)]
  exact and_iff_left (fun h => Nat.ne_of_gt l h.1)

end OneY.Normalization.Table
