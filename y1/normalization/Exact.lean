import Cancel

/-! # Exact transport through the active root from a transported first seam -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C X Y : Table} {x y K r L s k q i b m n : Nat} {f : Stretch}

theorem linear_border (l : f.Linear y) (a : y < x) (n : Nat) :
    f (border x y n) = border (f x) (f y) n := by
  unfold border
  rw [add_on l (Nat.le_of_lt a),l (Nat.le_of_lt a),Nat.add_sub_cancel_left]

theorem Tiles.seam_anchor (p : Peak A x K r y) (t : Tiles p.down B y x n)
    (u : Peak X (f x) L s (f y)) (l : f.Linear y)
    (z : Packed B C f (border x y n+1)) (h : Same C u.down (f x+1))
    (e : b ≤ n) (a : i < f y) : C k q i (f y+b*(x-y)) ↔ u.down k q i (f y) := by
  have yx := p.left
  cases b with
  | zero => simpa using h (k:=k) (q:=q) (i:=i) (Nat.lt_succ_of_lt u.left)
  | succ b =>
    have c : f y+(b+1)*(x-y) = f (border x y b) := by
      rw [border_succ yx,add_on l (Nat.le_refl _)]
    have d := f.adj.mpr (Nat.le_of_lt a)
    have g : f.dn i < x := Nat.lt_of_le_of_lt d yx
    have v := border_ge x y b
    have r₀ := border_ge x y n
    have w := border_mono x y (by omega : b ≤ n)
    have s' : u.down k q i (f y) ↔ C k q i (f x) :=
      (u.down_same u.left).trans ((u.left_iff a).symm.trans (h (Nat.lt_succ_self _)).symm)
    rw [s',c,z (by omega : border x y b < border x y n+1) (by omega : f.dn i < border x y b),
      z (by omega : x < border x y n+1) g,t.seam p (Nat.le_of_succ_le e) d,t.start (Nat.lt_succ_self _)]

theorem Tiles.extend_across (p : Peak A x K r y) (t : Tiles p.down B y x n)
    (u : Peak X (f x) L s (f y)) (l : f.Linear y)
    (a : Packed p.down u.down f (x+1)) (z : Packed B C f (border x y n+1))
    (h : Same C u.down (f x+1)) : Tiles u.down C (f y) (f x) n := by
  have yx := p.left
  have diff : f x-f y = x-y := by rw [l (Nat.le_of_lt yx),Nat.add_sub_cancel_left]
  refine ⟨h,?_⟩
  intro b e
  rw [diff]
  have s₀ := Packed.comp (t.block b e) z (by
    intro i u
    have w := border_mono x y e
    change push y (b*(x-y)) i < _
    unfold push; unfold border at *; split <;> omega)
  rw [← commute_at l] at s₀
  refine a.cancel_point s₀ l (Nat.le_of_lt yx) ?_
  exact initial_slide (h.restrict (Nat.le_of_lt (Nat.lt_succ_of_lt u.left)))
    (fun w => t.seam_anchor p u l z h e w)

/-- The active heights may be different, even on different reference rows.
Only agreement *after* lowering and continuity to the right are needed. -/
theorem Tiles.exact (p : Peak A x K r y) (t : Tiles p.down B y x n)
    (u : Peak X (f x) L s (f y)) (l : f.Linear y)
    (a : Packed p.down u.down f (x+1))
    (c : Tiles u.down C (f y) (f x) n) : Packed B C f (border x y n+1) := by
  have yx := p.left
  have r' := Nat.le_of_lt yx
  have z : f (x+1) = f x+1 := l.succ r'
  have v := border_ge x y n
  obtain ⟨D,_,h,g,_⟩ := Rebase.build_aux (by rw [z,u.down_n]; exact Nat.le_refl _) (a.congr t.start.symm)
    (l.sub (by omega : y ≤ x+1)) (by omega : x+1 ≤ border x y n+1)
  rw [z] at h
  have w := (t.extend_across p u l a g h).agree c u.left
  apply g.same w
  intro i b
  rw [← linear_border l yx n]
  exact Nat.lt_succ_of_le (f.mono (Nat.le_of_lt_succ b))

theorem Tiles.rebase (p : Peak A x K r y) (t : Tiles p.down B y x n)
    (u : Peak X (f x) L s (f y)) (l : f.Linear y)
    (a : Packed p.down u.down f (x+1)) (c : Tiles u.down C (f y) (f x) n)
    (lin : f.Linear m) (cut : m ≤ x) (one : f.Thin m)
    (wb : B.n = border x y n+1) (wc : C.n = border (f x) (f y) n+1) :
    Rebase B C f m := by
  have v := border_ge x y n
  refine ⟨by omega,?_,lin,?_,?_⟩
  · rw [wb,wc,l.succ (by have := p.left; omega : y ≤ border x y n),linear_border l p.left]
  · rw [wb]; exact t.exact p u l a c
  · intro k q i j e g
    rcases Nat.eq_or_lt_of_le e with rfl|b
    · exact one (lt g)
    · exact lin.thin b (lt g)

end OneY.Normalization.Table
