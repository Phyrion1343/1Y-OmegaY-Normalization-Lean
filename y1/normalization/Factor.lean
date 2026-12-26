import Returns

/-! # Factoring a failing period through a shorter matching return -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

/-- One step of cancellation in the reverse direction. If both
individual returns respect their upper bounds, and the composite
reaches its bound, the first return must still be exact. -/
theorem factor_one (l : a < i) (p : a ≤ r) (w : r ≤ a+e)
    (d : 0 < e) (v : 0 < L) (s : Slide A A a e i) (t : Slide A A r L (i+e))
    (f' : ¬ Over A a e i) (g' : ¬ Over A r L (i+e))
    (m' : Slide A B a (e+L) (i+1)) (pre : Same B A (i+e+L)) (cmp : AtMost B A (i+e+L)) :
    Slide A A a e (i+1) ∧ Slide A B r L (i+e+1) := by
  let f := Stretch.shift a e
  let g := Stretch.shift r L
  have m : Packed A B (g.comp f) (i+1) := by
    rw [show g.comp f = Stretch.shift a (e+L) from shift_pair p w L];exact m'
  have b : r < i+e := by omega
  have eq : f a = a+e := push_base _ _
  have ie : f i = i+e := push_right _ (Nat.le_of_lt l)
  have ge : g (i+e) = i+e+L := push_right _ (Nat.le_of_lt b)
  obtain ⟨X,u⟩ := move_last s l
  have g₀ : Packed X B g (i+e) := by
    apply (t.congr u.pre.symm).same pre.symm
    intro j hj
    rw [← ge]
    exact g.strict hj
  have g₁ := u.slide.cancel_point m (Stretch.linear_shift a e) (Nat.le_of_lt l)
    (g₀.restrict (by rw [eq];omega))
  rw [ie] at g₁
  have c : Match A (i+e) X (i+e) (i+e) := by
    rcases compare_cols A (i+e) X (i+e) (i+e) with q|q|q
    · exact q
    rotate_left
    · exact False.elim (f' ⟨d,l,X,u.slide,u.pre,q⟩)
    obtain ⟨Y,y⟩ := move_last t b
    have v' := q.map y.slide g₁ (by rw [ge];exact y.pre.trans pre.symm) (Stretch.shift_thin b L)
    rw [ge] at v'
    apply False.elim
    apply g'
    refine ⟨v,b,Y,y.slide,y.pre,?_⟩
    rcases cmp with z|z
    · exact v'.change_right (pre.extend z).symm
    exact v'.trans z (y.pre.trans pre.symm)
  have e' := u.pre.extend c.symm
  refine ⟨u.slide.same e' ?_,g₁.congr e'⟩
  intro j w'
  rw [← ie]
  exact Nat.lt_succ_of_le (f.mono (Nat.le_of_lt_succ w'))

def Prior (A : Table) (t : Nat) := Regular (A.take t)

theorem Prior.block (h : Prior A t) (l : i+d < t) : ¬Over A r d i :=
  fun v => h (v.change ((take_same _ _).restrict l))

theorem Over.factor (h : Over A a (e+L) j) (w : Prior A (j+(e+L)))
    (p : a ≤ r) (b : r ≤ a+e) (d : 0 < e) (v : 0 < L)
    (s : Slide A A r L (a+e+1)) : Over A r L (j+e) := by
  have z := h.start
  have base : Slide A A a e (a+1) := by
    refine s.cancel_right (f:=Stretch.shift a e) ?_ ?_
    · rw [shift_pair p b];exact h.prior.restrict z
    · intro i hi;change push _ _ _ < _;unfold push;split <;> omega
  have both : ∀ i, a < i → i ≤ j → Slide A A a e i ∧ Slide A A r L (i+e) := by
    intro i u
    induction u with
    | refl => exact fun _ => ⟨base,by rw [show a+1+e = a+e+1 by omega];exact s⟩
    | @step i l ih =>
      intro t
      obtain ⟨f,g⟩ := ih (by omega)
      rw [show i+1+e = i+e+1 by omega]
      exact factor_one l p b d v f g (w.block (by omega)) (w.block (by omega))
        (h.prior.restrict t) (Same.refl _ _) (.inl (fun ⦃_ _ _⦄ _ => Iff.rfl))
  obtain ⟨f,g⟩ := both j z (Nat.le_refl _)
  obtain ⟨B,u,y,q⟩ := h.failed
  rw [← Nat.add_assoc] at y q
  apply Classical.byContradiction
  intro bad
  exact bad ⟨v,by omega,B,(factor_one z p b d v f g (w.block (by omega)) bad u y
    (.inr q)).2,y,q⟩

end OneY.Normalization.Table
