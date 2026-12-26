import Period
import Duplicate

/-! # Two independent branches fit strictly below their common parent -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C D Z : Table} {x y m K g d n : Nat} {p : Peak A x K g y}

theorem Tiles.small (h : Tiles p.down B y x n) (w : A.n = x+1)
    (l : C.n ≤ border x y n+1) (s : Same C B C.n) : C.rho < A.rho := by
  obtain ⟨D,r,v,Y,g,a⟩ := p.move w (n+1)
  have u : border x y n < border x y (n+1) := border_strict p.left (Nat.lt_succ_self n)
  have b := (g.restrict (Nat.le_succ n)).agree h p.left
  exact lt_of_le_of_lt (((a.restrict (by omega)).trans
    ((b.restrict l).trans s.symm)).le (by omega) rfl) (step_lt r)

theorem Ins.cover (h : Ins C D m d) (pre : Same D Z (m+d)) (w : C.n+d ≤ Z.n)
    (s : Slide C Z m d C.n) : Into D Z := by
  let f := Stretch.shift m d
  have r : f m = m+d := push_base m d
  have a : Injects C Z f.up := by
    refine ⟨?_,fun e _ => f.strict e,fun ⦃_ _ _ _⦄ l e => (s.image l).mpr e⟩
    intro i l
    change push m d i < Z.n
    unfold push; split <;> omega
  have u := h.size
  exact ⟨_,h.rebase.lift_embedding a (fun _ _ => rfl) (fun _ l _ => f.mono l)
    (by rw [r]; omega) (by rwa [r])⟩

/-- An independent repetition of a prefix fits below a table returning
to the start of the repeated piece. -/
theorem Ins.below_repeat (h : Ins C D m d) (w : C.n = m+d) (a : Same D C (m+d))
    (r : Same C B (m+d)) (t : Touch B m (m+d)) : D.rho ≤ B.rho := by
  have z := t.bound
  obtain ⟨M,b,s⟩ := Ins.build (Same.refl B m) (d:=d) (by omega) (by omega)
  rw [← duplicate b s t]
  exact (b.cmp h (s.trans (a.trans r).symm) r.symm (by omega)).le
    (by rw [b.width]; omega) (by rw [h.width,w])

/-- At the active root the second independent copy embeds into the actual
later blocks, whether the lowered seam returns to the root or not. -/
theorem Tiles.repeat_root (t : Tiles p.down Z y x n) (w : A.n = x+1)
    (l : C.n = border x y n) (b : Same C Z C.n)
    (h : Ins C D y d) (z : C.n = y+d) (pre : Same D C C.n) :
    D.rho < A.rho := by
  obtain ⟨U,r,v,Y,g,a⟩ := p.move w (n+(n+1))
  have dn : d = (n+1)*(x-y) := by
    rw [border_succ p.left] at l
    omega
  have ww : U.n = C.n+d := by
    rw [v,l,dn]
    unfold border; rw [Nat.add_mul]; omega
  have le : n ≤ n+(n+1) := by omega
  have r₀ := border_mono x y le
  have s : Same C Y C.n := b.trans ((t.agree (g.restrict le) p.left).restrict (by omega))
  have u : Same C U C.n := s.trans (a.symm.restrict (by omega))
  suffices Slide C U y d C.n by
    exact lt_of_le_of_lt (h.cover (by rw [← z]; exact pre.trans u) (by omega) this).le (step_lt r)
  have g' : Slide Y Y y d (border x y n+1) := by
    rw [dn]; exact g.period p.left (by omega) (Nat.le_refl _)
  apply Packed.same ((g'.restrict (by omega : C.n ≤ border x y n+1)).congr s.symm) a.symm
  intro i v'
  change push y d i < _
  unfold push; split <;> omega

/-- Two-branch bound (10). The alternative allows the cut to be the final
column, provided its first lowered seam still reaches the active root. -/
theorem two_branches (w : A.n = x+1) (c : Goes C A)
    (h : Ins C D m d) (z : C.n = m+d) (pre : Same D C C.n)
    (link : Touch A m x ∨ (m = x ∧ Touch p.down y x))
    (large : x < C.n) : D.rho < A.rho := by
  obtain ⟨n,B,t,l,b⟩ := p.at_end w c
  have bn : 0 < n := by
    cases n with
    | zero => simp [border] at l; omega
    | succ => omega
  have same : Same C B C.n := by rwa [l]
  by_cases eq : m = y
  · subst m
    exact t.repeat_root w l same h z pre
  have e : Touch B m (border x y n) := by
    rcases link with a|⟨r,k⟩
    · exact t.returns (Nat.le_refl _) (p.survives a eq)
    · subst m; exact t.returns_at bn (Nat.le_refl _) k
  let R := B.take (border x y n+1)
  have r : R.n = border x y n+1 := Nat.min_eq_left e.bound
  have u : Same R B (border x y n+1) := take_same _ _
  have y' : Touch R m (m+d) := by
    rw [← z,l]; exact e.change u (Nat.lt_succ_self _)
  have q : Same C R (m+d) :=
    (same.restrict (by omega)).trans (u.symm.restrict (by omega))
  exact lt_of_le_of_lt (h.below_repeat z (by rw [← z]; exact pre) q y')
    (t.small w (by omega : R.n ≤ _) (by rw [r]; exact u))

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.two_branches
