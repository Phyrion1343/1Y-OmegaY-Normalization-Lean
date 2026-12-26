import Shortest

/-! # Local reachability of the shortest controller -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

theorem Over.ordered_witness (v : Over A r d j) (o : Ordered A) :
    ∃ B, Ordered B ∧ Slide A B r d (j+1) ∧ Same B A (j+d) ∧ Short B (j+d) A (j+d) (j+d) := by
  obtain ⟨B,s,h,b⟩ := v.failed
  have w := v.start
  have n := v.bound_end
  obtain ⟨Z,y⟩ := move_last v.prior w
  have u := slide_same y.slide s w ((y.pre.trans h.symm).restrict (by omega))
  exact ⟨Z,o.slide y.slide (by rw [y.width];omega) o (y.pre.restrict (by omega)),
    y.slide,y.pre,u.symm.short b⟩

/-- When a comparison fails at a raised last digit but has not failed
on the original prefix, it must have matched its original digit. -/
theorem Rise.equality (h : Rise A G (j+d) K k a) (v : Over G r d j)
    (u : ¬ Over A r d j) : Slide A A r d (j+1) := by
  have d' := v.width
  have z := v.start
  obtain ⟨B,o,s,w,c⟩ := v.ordered_witness h.ordered
  have l := w.trans h.pre
  have t := s.congr (h.pre.restrict (by omega : j+1 ≤ j+d))
  rcases h.peak.floor w c o with m|m
  · have p := (w.trans h.peak.down_same.symm).extend m
    apply t.same (p.trans h.same)
    intro i b
    change push _ _ _ < _
    unfold push;split <;> omega
  exact False.elim (u ⟨d',z,B,t,l,m.change_right h.same.symm⟩)

theorem Shortest.reach (h : Shortest A a m t) (z : Rise A G m K k a)
    (l : a < x) (v : x ≤ m) {i q b} (u : Rise A F x i q b) : Comes G F := by
  have last := h.bad.start
  have bound := h.bad.bound_end
  rcases Nat.eq_or_lt_of_le v with e|e
  · subst x;exact .inl (z.unique u)
  have w' := z.width
  have u' := u.change (z.pre.restrict e) (by omega)
  apply Classical.byContradiction
  intro c
  obtain ⟨n,r,y,f,⟨d,j,rfl,rfl,v'⟩,H,L,g,n'⟩ := u'.failure z.ordered c
  have first := v'.start
  have d' := v'.width
  have w := v'.bound_end
  have eq : j+d = m := by
    rcases Nat.eq_or_lt_of_le (show j+d ≤ m by omega) with eq|eq
    · exact eq
    exact False.elim (h.prior.block (by omega : j+d < t)
      (v'.change (z.pre.symm.restrict eq)))
  subst m
  have slides := z.equality v' (h.prior.block last)
  have n'' := n'.change (z.pre.symm.restrict (by omega : r+d+1 ≤ j+d)) (by omega)
  have ar : a ≤ r := by
    apply Nat.le_of_not_lt
    intro ra
    apply n''.peak.no_cross n''.ordered n''.same.symm ra (by omega)
    intro i n q p w'' g'
    exact slides.across p (Nat.lt_trans w'' (by omega : a < r+d))
      (Nat.le_of_lt first) (Nat.le_refl _) ((z.anchor w'').mp g')
  have g' := h.no_factor ar d' (by omega)
    (by rw [Nat.add_sub_cancel];exact slides)
  omega

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Shortest.reach
