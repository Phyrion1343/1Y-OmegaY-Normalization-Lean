import CompareCols

/-! # There is no ordered column strictly between a column and its seam -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B : Table} {x y K r j k q i : Nat}

/-- A strict difference to the left of y cannot be a missing bit
if the peak at y is present in both columns. -/
theorem Peak.fixed_left (p : Peak A x K r y) (s : Same B A x)
    (b : B K r y x) (u : A k q i x) (l : i < y) : B k q i x := by
  have t := p.lower_path u (Nat.le_trans (le u) (Nat.le_of_lt l))
  have v := bit_below s.symm p.left t b (by
    rcases Nat.eq_or_lt_of_le (p.high t).1 with h|h
    · exact .inr ⟨h,(p.high t).2.1 h⟩
    · exact .inl h)
  exact (branch v l).mpr ((s p.left).mpr ((branch t l).mp u))

theorem Peak.no_between (p : Peak A x K r y) (s : Same B A x)
    (h : Short B x A x x) (o : Behind B y x y) :
    ¬ Short p.down x B x x := by
  obtain ⟨i,k,q,l,b,a,c⟩ := h
  rintro ⟨v,u,w,t,g,f,e⟩
  have ref : y ≤ i := Nat.le_of_not_lt fun z =>
    a (p.fixed_left s ((c z p.left).mpr p.bit) b z)
  have after : ∀ {i k q}, y < i → (p.down k q i x ↔ A k q i x) := by
    intro i k q u
    rw [p.right_iff (Nat.le_of_lt u)]
    exact and_iff_left (fun h => Nat.ne_of_gt u h.1)
  rcases Nat.lt_trichotomy i v with z|z|z
  · exact f ((after (Nat.lt_of_le_of_lt ref z)).mpr ((c z t).mp g))
  · subst v
    have d := nested_bits s.symm l b g a
    obtain ⟨rfl,rfl,rfl⟩ : i = y ∧ u = K ∧ w = r :=
      Classical.byContradiction fun z => f ((p.right_iff ref).mpr ⟨d,z⟩)
    have v' := p.high b
    exact a (bit_below s.symm p.left b g (by
      rcases Nat.eq_or_lt_of_le v'.1 with h|h
      · exact .inr ⟨h,v'.2.1 h⟩
      · exact .inl h))
  rcases Nat.eq_or_lt_of_le ref with a'|a'
  · subst i
    have rel : ∀ {k q b}, b < y → (B k q b y ↔ p.down k q b x) :=
      fun l' => (s p.left).trans (p.left_iff l').symm
    obtain ⟨b,k',q',u',w',r',g'⟩ := o z g (fun z' => f ((rel z).mp z'))
    exact g' ((e u' (Nat.lt_trans w' p.left)).mp ((rel w').mp r'))
  exact a ((e z l).mp ((after a').mpr b))

theorem Peak.floor (p : Peak A x K r y) (s : Same B A x)
    (h : Short B x A x x) (o : Ordered B) :
    Match B x p.down x x ∨ Short B x p.down x x :=
  (compare_cols B x p.down x x).imp_right fun v =>
    v.resolve_right (p.no_between s h (o p.left))

theorem high_agrees (v : A K j j (j+1)) (h : ∀ {k q i}, A k q i j → k < K) :
    Match A j A (j+1) j := by
  intro k q i l
  have eq : A K j j (j+1) := v
  constructor
  · intro b
    have w := layer eq (h b)
    have a := refine w (root b)
    exact (branch a l).mpr b
  intro b
  have qj := Nat.lt_of_le_of_lt (le b) l
  by_cases z : k ≤ K
  · have d : A k j j (j+1) := by
      rcases Nat.eq_or_lt_of_le z with rfl|s
      · exact v
      · exact layer v s
    exact (branch (refine d (prior (root b) d qj)) l).mp b
  have u := layer b (Nat.lt_of_not_ge z)
  exact False.elim (Nat.lt_irrefl K (h (prior u v l)))

theorem ordered_last (l : A.n = x+1) (h : Ordered (A.take x))
    (e : ∀ j, j < x → Behind A j x j) : Ordered A := by
  intro j t v k q i a b c
  have s := bound b
  rcases Nat.eq_or_lt_of_le (by omega : t ≤ x) with rfl|r
  · exact e _ v a b c
  exact ((h v).same (take_same A x).symm (Nat.lt_trans v r) r) a b c

theorem ordered_high (w : A.n = j+1+1)
    (pre : Ordered (A.take (j+1))) (h : Match A j A (j+1) j) : Ordered A := by
  apply ordered_last w pre
  intro i l k q t a b z
  have r := Nat.le_of_lt_succ l
  have v := (h (Nat.lt_of_lt_of_le a r)).mpr b
  rcases Nat.eq_or_lt_of_le r with rfl|u
  · exact False.elim (z v)
  obtain ⟨m,K,p,l',u',b',c'⟩ := ((pre u).same (take_same _ _).symm l (Nat.lt_succ_self _)) a v z
  exact ⟨m,K,p,l',u',b',fun e => c' ((h (Nat.lt_trans u' u)).mpr e)⟩

end OneY.Normalization.Table
