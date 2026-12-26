import TableRank

/-! # Lowering a finite table to a prescribed active bit -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B : Table} {x y K r k q i j : Nat}

/-- Every bit other than the current peak survives a single lowering. -/
theorem Peak.persist (p : Peak A x K r y) (z : A k q i x)
    (other : ¬ (i = y ∧ k = K ∧ q = r)) : p.down k q i x := by
  rcases Nat.lt_or_ge i y with l|l
  · exact (p.left_iff l).mpr
      ((branch (p.lower_path z (Nat.le_trans (le z) (Nat.le_of_lt l))) l).mp z)
  · exact (p.right_iff l).mpr ⟨z,other⟩

/-- If this row is present at i, any strictly higher relation at i
implies the requested bit. The sending and receiving tables need
only agree at i and earlier columns. -/
theorem lift_lower (a : A k q i j) (e : B K r i x) (s : Same A B (i+1))
    (l : k < K ∨ k = K ∧ q ≤ r) : B k q i x := by
  rcases l with l|⟨rfl,l⟩
  · have h := layer e l
    rcases Nat.eq_or_lt_of_le (le a) with rfl|t
    · exact h
    · exact refine h ((s (Nat.lt_succ_self i)).mp (source a t))
  rcases Nat.eq_or_lt_of_le l with eq|t
  · rw [eq]; exact e
  · have ri := le e
    have b := (s (Nat.lt_succ_self i)).mp (source a (Nat.lt_of_lt_of_le t ri))
    apply refine e
    rcases Nat.eq_or_lt_of_le ri with rfl|u
    · exact b
    · exact prior b (source e u) t

theorem lower_of_absent (a : A k q i j) (e : B K r i x)
    (s : Same A B (i+1)) (l : ¬ A K r i j) : k < K ∨ k = K ∧ q < r := by
  by_cases t : K < k ∨ K = k ∧ r ≤ q
  · exact False.elim (l (lift_lower e a s.symm t))
  omega

/-- Lower repeatedly until the selected bit, rather than a higher one,
is active. This also works in a non-numeric table. -/
theorem select_peak (w : A.n = x+1) (b : A K r y x) :
    ∃ G, G.n = x+1 ∧ Same G A x ∧ Peak G x K r y ∧ (G = A ∨ Desc G A) := by
  induction A using (InvImage.wf Table.rho Ordinal.lt_wf).induction with
  | h A ih =>
    rcases split_last A x with z|⟨k,q,i,p⟩
    · exact False.elim (z b)
    by_cases g : y = i ∧ K = k ∧ r = q
    · obtain ⟨rfl,rfl,rfl⟩ := g
      exact ⟨A,w,Same.refl _ _,p,.inl rfl⟩
    have t := p.desc w
    obtain ⟨G,l,h,u,v⟩ := ih p.down (desc_lt t) p.down_n (p.persist b g)
    refine ⟨G,l,h.trans p.down_same,u,.inr ?_⟩
    rcases v with rfl|a
    · exact t
    · exact Relation.TransGen.trans a t

end OneY.Normalization.Table
