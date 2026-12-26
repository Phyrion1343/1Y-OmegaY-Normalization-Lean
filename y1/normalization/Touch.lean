import Mixed

/-! # Bottom paths and the case when a seam cuts the last connection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V : Table} {i j t k q x y K g n m d : Nat}

/-- The bottom path of column j visits i. -/
def Touch (A : Table) (i j : Nat) := ∃ k q, A k q i j

theorem touch (e : A k q i j) : Touch A i j := ⟨k,q,e⟩

theorem Touch.lt (e : Touch A i j) : i < j := by
  obtain ⟨_,_,h⟩ := e; exact Table.lt h

theorem Touch.bound (e : Touch A i j) : j < A.n := by
  obtain ⟨_,_,h⟩ := e; exact Table.bound h

theorem Touch.map {f : Nat → Nat} (e : Touch A i j) (h : Injects A B f) :
    Touch B (f i) (f j) := by
  obtain ⟨_,_,g⟩ := e
  exact touch (h.apply g)

theorem Touch.change (e : Touch A i j) (h : Same B A n) (l : j < n) : Touch B i j := by
  obtain ⟨_,_,g⟩ := e; exact touch ((h l).mpr g)

theorem Touch.base (e : Touch A i j) : ∃ q, A 0 q i j := by
  obtain ⟨k,q,h⟩ := e
  cases k with
  | zero => exact ⟨q,h⟩
  | succ => exact ⟨i,layer h (by omega)⟩

theorem Touch.trans (a : Touch A i j) (b : Touch A j t) : Touch A i t := by
  obtain ⟨p,u⟩ := a.base
  obtain ⟨q,v⟩ := b.base
  rcases Nat.lt_trichotomy p q with h|h|h
  · have l : q ≤ j := Table.le v
    have e : A 0 p p q := by
      rcases Nat.eq_or_lt_of_le l with rfl|r
      · exact root u
      · exact prior (root u) (source v r) h
    exact touch (Table.trans u (refine v e))
  · subst q; exact touch (Table.trans u v)
  · have l := Nat.lt_trans h (Nat.lt_of_le_of_lt (Table.le u) (Table.lt u))
    exact touch (Table.trans (refine u (prior (source v l) (root u) h)) v)

theorem Touch.earlier (a : Touch A i t) (b : Touch A j t) (l : i < j) : Touch A i j := by
  obtain ⟨p,u⟩ := a.base
  obtain ⟨q,v⟩ := b.base
  rcases Nat.lt_trichotomy p q with h|h|h
  · exact touch ((branch (refine v (prior (root u) (root v) h)) l).mp u)
  · subst q; exact touch ((branch v l).mp u)
  · exact touch ((branch v l).mp (refine u (prior (root v) (root u) h)))

theorem Peak.survives (p : Peak A x K g y) (e : Touch A i x) (l : i ≠ y) :
    Touch p.down i x := by
  obtain ⟨k,q,u⟩ := e
  rcases Nat.lt_or_ge i y with t|t
  · exact touch ((p.left_iff t).mpr
      ((branch (p.lower_path u (Nat.le_trans (le u) (Nat.le_of_lt t))) t).mp u))
  · exact touch ((p.right_iff t).mpr ⟨u,fun e => l e.1⟩)

theorem Peak.lower_touch (p : Peak A x K g y) (a : y ≤ i) (b : Touch p.down i x) :
    Touch p.down y x := by
  obtain ⟨k,q,u⟩ := b
  obtain ⟨v,_⟩ := (p.right_iff a).mp u
  rcases p.right_low a u with l|⟨r,h⟩
  · exact touch ((p.right_iff (Nat.le_refl y)).mpr ⟨layer p.bit l,fun e => Nat.ne_of_lt l e.2.1⟩)
  · exact touch ((p.right_iff (Nat.le_refl y)).mpr
      ⟨p.lower_path v (by have := p.root_le; omega),fun e => Nat.ne_of_lt h e.2.2⟩)

/-- When lowering kills the edge to the root the virtual copy is independent. -/
theorem Virtual.independent {p : Peak A (m+d) K g m} (v : Virtual p V)
    (w : A.n = m+d+1) (e : ¬ Touch p.down m (m+d)) : Ins A V m d := by
  have h : Slide A V m d (m+d+1) := by simpa using v.packed
  have vw := v.width
  have no : ∀ {k q i}, m ≤ i → ¬ V k q i (m+d) :=
    fun t a => e (p.lower_touch t (touch ((v.start (Nat.lt_succ_self _)).mp a)))
  refine ⟨by omega,by omega,?_,?_⟩
  · intro k q i j l
    exact shift_image h (by omega)
  · intro k q i j a b c z
    have t := bound z
    rcases Nat.eq_or_lt_of_le c with r|r
    · subst j; exact no a z
    · have u : m < j-d := by omega
      rw [show j = push m d (j-d) by rw [push_right _ (Nat.le_of_lt u)]; omega] at z
      exact no a ((shift_middle h (by omega : j-d < m+d+1) u a b).mp z).1

end OneY.Normalization.Table
