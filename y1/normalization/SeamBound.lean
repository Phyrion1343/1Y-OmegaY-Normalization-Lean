import PinMove

/-! # A shifted subcolumn of the seam stays below its controller -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C D X Y : Table} {m a d K r x y k q i : Nat} {f : Stretch}

/-- Lowering after a prefix change may leave extra rows, but never
loses one of the demands from the earlier lowering. -/
theorem Rebase.down_subset (b : Rebase A B f m) (p : Peak A x K r y) (l : m ≤ x)
    (t : Rebase p.down D f m) (s : Same D B (f m)) (z : D k q i (f x)) :
    (b.peak l p).down k q i (f x) := by
  have pre := t.same_tail b s p.down_same l
  obtain ⟨h,u⟩ := (t.rel l).mp z
  have e := t.clean l z
  have w : Admit B f k q i := (admit_same pre (f.strict e)
    (f.strict (Nat.lt_of_le_of_lt (f.dn_mono (le z)) e))).mp h
  rcases Nat.lt_or_ge i (f y) with j|j
  · rw [(b.peak l p).left_iff j]
    rcases Nat.eq_or_lt_of_le (f.adj.mpr (Nat.le_of_lt j)) with a|a
    · rcases w.2 with g|g
      · rw [a] at g
        exact False.elim (Nat.ne_of_lt j g)
      · rwa [a] at g
    · exact (b.packed (Nat.lt_trans p.left (bound p.bit)) a).mpr ⟨w,(p.left_iff a).mp u⟩
  exact (b.after_peak l p (b.peak l p) j).mpr (.inl ⟨w,u⟩)

/-- A shifted copy of a subcolumn of the front seam is below the
controller, even when the subcolumn by itself is not a child. -/
theorem Holds.part (h : Holds A X a d) (p : Peak A x K r y) (w : A.n = x+1)
    (ax : a < x) (s : Same D A x)
    (end' : ∀ {k q i}, D k q i x → p.down k q i x)
    (len : X.n = x+d+1) (t : Slide D X a d (x+1)) : X.rho < A.rho := by
  let g := Stretch.shift a d
  have gx : g x = x+d := push_right _ (Nat.le_of_lt ax)
  obtain ⟨C,c,l,Y,v,j⟩ := p.move w 1
  have sl : x+1 ≤ C.n := by rw [l];have := p.left;simp only [border,Nat.one_mul];omega
  have eq := (j.restrict (by rw [← l];exact sl : x+1 ≤ border x y 1)).trans v.start
  have earlier : Same D C x := s.trans
    (p.down_same.symm.trans (eq.symm.restrict (Nat.le_succ _)))
  obtain ⟨E,e,b,ew⟩ :=
    ((t.restrict (Nat.le_succ x)).congr earlier).extend (by omega : x ≤ C.n-1)
  rw [gx] at e
  rw [Nat.sub_add_cancel (by omega : 1 ≤ C.n)] at b
  have u : E.n = C.n+d := by
    rw [ew]
    change push a d (C.n-1)+1 = _
    rw [push_right _ (by omega : a ≤ C.n-1)];omega
  have v' := h c u (e.restrict (by omega)) b
  suffices Into X E from lt_of_le_of_lt this.le v'
  refine ⟨id,fun a => by simp only [id];omega,fun r _ => r,?_⟩
  intro k q i j lj z
  change E k q i j
  rw [len] at lj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lj) with u'|u'
  case inr => exact (e u').mpr z
  subst j
  rw [← gx] at z e ⊢
  have t' := Stretch.shift_thin ax d (lt z)
  obtain ⟨ad,o⟩ := (t (Nat.lt_succ_self _) t').mp z
  apply (b sl t').mpr
  exact ⟨(admit_same e (g.strict t') (g.strict
    (Nat.lt_of_le_of_lt (g.dn_mono (le z)) t'))).mpr ad,
    (eq (Nat.lt_succ_self _)).mpr (end' o)⟩

theorem Controlled.swap_target (h : Controlled A X a d) (v : a+d < X.n)
    (e : Same Y X (a+d+1)) : Controlled A Y a d := by
  intro B T f b t l u
  obtain ⟨W,p,s⟩ := t.change (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) v)
    (e.symm.restrict (Nat.succ_le_succ (Nat.le_add_right _ _)))
  have pre := p.same_tail t s e.symm (Nat.succ_le_succ (Nat.le_add_right _ _))
  rw [show f (a+d+1) = f a+d+1 by rw [l (by omega : a ≤ a+d+1)];omega] at pre
  intro U E c ew start sl
  exact h b p l (u.trans s.symm) c ew (start.trans pre.symm) sl

theorem Controlled.shifted (ctrl : Controlled A X a d) (p : Peak A x K r y)
    (w : A.n = x+1) (ax : a < x) (dp : 0 < d)
    (z : X.n = x+d+1) (sl : Slide p.down X a d (x+1))
    (old : Same X A (a+1)) (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1))
    (l : f.Linear a) (pre : Same Y B (f a+1)) (gap : Within X B f a d) :
    Y.rho < B.rho := by
  obtain ⟨U,t,s⟩ := b.change (by rw [p.down_n];omega : a+1 ≤ p.down.n)
    (p.down_same.restrict ax)
  have same := pre
  rw [← l.succ (Nat.le_refl _)] at same
  have gap' : Within X U f a d := by
    intro k q i t' u v
    exact gap t' u ((s (f.strict (Nat.lt_succ_self _))).mp v)
  have slide' := Rebase.transport_slide sl t c l
    (by rw [← l.succ (Nat.le_refl _)]; exact same.trans s.symm) gap' dp
    (by omega) (Nat.le_refl _) (by omega) (old.trans (p.down_same.symm.restrict ax))
  rw [l.succ (Nat.le_of_lt ax)] at slide'
  exact (ctrl b c l same.symm).part (b.peak ax p) (b.end_eq ax w) (f.strict ax)
    (t.same_tail b s p.down_same ax) (fun q => b.down_subset p ax t s q)
    (by rw [c.end_eq (by omega : a+1 ≤ x+d) z,add_on l (Nat.le_of_lt ax)]) slide'

theorem Scene.shifted {n j : Nat} {P : Scene n j} (ctrl : Controlled P.rhs P.lhs P.a d)
    (p : Peak P.rhs x K r y) (w : P.rhs.n = x+1) (ax : P.a < x) (dp : 0 < d)
    (z : P.lhs.n = x+d+1) (sl : Slide p.down P.lhs P.a d (x+1))
    (top : P.Supports P.lhs d) :
    P.A.rho ≤ P.B.rho := by
  apply P.compare
  intro Q f v
  have u := v.maps
  exact le_of_lt (ctrl.shifted p w ax dp z sl (P.leftS.trans P.rightS.symm)
    u.right u.left u.linear v.window.same.symm (top.within v Q.rightS))

end OneY.Normalization.Table
