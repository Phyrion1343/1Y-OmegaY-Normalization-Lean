import LowMap

/-! # Rearranging two successive shifts at an outer root -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V Y W X : Table} {x y K r L s a d e : Nat}

/-- Shift the last block of a virtual copy by a larger anchor.
Its new peak is strictly to the right of the enlarged group. -/
theorem Virtual.under_slide {p : Peak A x K r y} (v : Virtual p V)
    (t : Slide V Y a d V.n) (l : y ≤ a) (b : a < x) :
    ∃ q : Peak Y (x+(x-y)+d) K (push a d (push y (x-y) r)) (x+d),
      Slide v.peak.down q.down a d V.n := by
  let f := Stretch.shift y (x-y)
  let g := Stretch.shift a d
  have fy : f y = x := v.first
  have fx : f x = x+(x-y) := push_right _ (Nat.le_of_lt p.left)
  have ax : a < f x := Nat.lt_trans b v.old_end
  have end' : g (f x) = x+(x-y)+d := by
    change push a d (f x) = _; rw [push_right _ (Nat.le_of_lt ax),fx]
  have root' : g (f y) = x+d := by rw [fy]; exact push_right _ (Nat.le_of_lt b)
  have old : Slide V Y a d (f x+1) := by rw [← v.last]; exact t
  have pk := old.peak (Stretch.shift_thin ax d) v.peak
  have singleton : ∀ {i j}, j ≠ a → g.dn i = j → i = g j := by
    intro i j neq e
    change pull a d i = j at e
    change i = push a d j
    rcases Nat.lt_or_ge i a with g'|g'
    · rw [pull_left d (Nat.le_of_lt g')] at e
      rw [← e,push_left d g']
    · have w : a+d ≤ i := by
        by_cases u : i ≤ a+d
        · exact False.elim (neq (e.symm.trans (pull_gap g' u)))
        · omega
      rw [← e,push_pull w]
  have ra : f r ≠ a := by
    rcases Nat.eq_or_lt_of_le p.root_le with eq|lt
    · rw [eq,fy];omega
    · change push y (x-y) r ≠ a
      rw [push_left _ lt];omega
  have out : Slide v.peak.down pk.down a d V.n := by
    rw [v.last]
    apply Packed.down old
    · intro k q i eq hi _
      exact False.elim (Nat.ne_of_lt hi (singleton (by change f y ≠ a; omega) eq))
    · intro q e _
      exact singleton ra e
  change Peak Y (g (f x)) K (g (f r)) (g (f y)) at pk
  change ∃ q : Peak Y _ K (g (f r)) _, _
  revert pk
  rw [end',root']
  exact fun h t => ⟨h,t⟩

theorem slide_early (h : Slide A B y e (x+1)) (b : Slide B Y a d (x+e+1))
    (l : y ≤ a) (t : a ≤ y+e) : Slide A Y y (e+d) (x+1) := by
  have eq : (Stretch.shift a d).comp (Stretch.shift y e) = Stretch.shift y (e+d) := by
    apply Stretch.ext_up
    intro i
    change push a d (push y e i) = push y (e+d) i
    unfold push; repeat' split
    all_goals omega
  have r := Packed.comp h b (by
    intro i j; change push y e i < x+e+1
    unfold push; split <;> omega)
  rwa [eq] at r

theorem slide_earlier (h : Slide A B y (x-y) (x+1))
    (b : Slide B Y a d (x+(x-y)+1)) (l : y ≤ a) (t : a < x) :
    Slide A Y y (x+d-y) (x+1) := by
  rw [show x+d-y = x-y+d by omega]
  exact slide_early h b l (by omega)

theorem slide_initial (c : Same W Y (y+1)) (l : y < a) :
    Slide Y W a d (y+1) := by
  apply slide_of_fields
  · intro k q i j u
    by_cases h : q ≤ i ∧ i < j
    · rw [push_left _ (by omega : q < a),push_left _ (by omega : i < a),
        push_left _ (by omega : j < a)]
      exact c u
    · exact iff_of_false (fun e => h ⟨(Stretch.shift a d).reflects (le e),
        Nat.lt_of_not_ge (fun t => Nat.not_le.mpr (lt e) (push_mono _ _ t))⟩)
        (fun e => h ⟨le e,lt e⟩)
  · intro k q i j u v; omega
  · intro k q i j u v; omega

theorem slide_cancel (h : Slide A X a d (x+1)) (r : Slide A Y y e (x+1))
    (b : Slide X W y e (x+d+1)) (l : y ≤ a) (t : a < x)
    (s : Slide Y W (a+e) d (y+e+1)) :
    Slide Y W (a+e) d (x+e+1) := by
  have eq : (Stretch.shift y e).comp (Stretch.shift a d) =
      (Stretch.shift (a+e) d).comp (Stretch.shift y e) := by
    apply Stretch.ext_up
    intro i
    change push y e (push a d i) = push (a+e) d (push y e i)
    unfold push; repeat' split
    all_goals omega
  have p := Packed.comp h b (by
    intro i j; change push a d i < x+d+1
    unfold push; split <;> omega)
  rw [eq] at p
  have q := r.cancel_point p (Stretch.linear_shift _ _) (by omega)
    (by change Slide Y W (a+e) d (push y e y+1); rw [push_base]; exact s)
  rwa [show (Stretch.shift y e).up x = x+e from push_right _ (by omega : y ≤ x)] at q

end OneY.Normalization.Table
