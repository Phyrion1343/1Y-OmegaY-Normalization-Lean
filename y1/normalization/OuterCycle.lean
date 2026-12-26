import OuterMap

/-! # Reapplying the same outside comparison after a virtual copy -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A X V Y W : Table} {x y K r L s a d : Nat}

/-- Form Y by moving a virtual copy of A to the anchor already present
in X. Through the first seam this gives exactly the lowered X. -/
theorem place_virtual (p : Peak A x K r y) (u : Peak X (x+d) L s y)
    (v : Virtual p V) (b : a < x) (h : Slide p.down u.down a d (x+1)) :
    ∃ Y, Same Y u.down (x+d+1) ∧ Slide V Y a d V.n ∧ Y.n = V.n+d := by
  have xw := v.width
  have t := p.left
  have eq : V.n-1+1 = V.n := by omega
  have pre : Same u.down V a :=
    (shift_same h (by omega)).trans (v.start.symm.restrict (by omega))
  obtain ⟨Y,z,g,w⟩ := extend_slide (d:=d) pre (by omega : a < V.n-1)
    (fun r => (shift_anchor h (by omega) r).trans (v.start (Nat.lt_succ_of_lt b)).symm)
  rw [eq] at g
  have j := (g.restrict (by omega : x+1 ≤ V.n)).congr v.start
  exact ⟨Y,slide_same j h b z,g,by omega⟩

theorem placed_peak {p : Peak A x K r y} (v : Virtual p V) (s : Slide V Y a d V.n)
    (l : y ≤ a) (b : a < x) :
    ∃ q : Peak Y (x+(x+d-y)) K (push a d (push y (x-y) r)) (x+d),
      Slide v.peak.down q.down a d V.n ∧ Slide p.down q.down y (x+d-y) (x+1) := by
  have h := v.under_slide s l b
  rw [show x+(x-y)+d = x+(x+d-y) by omega] at h
  obtain ⟨q,t⟩ := h
  exact ⟨q,t,slide_earlier v.lowered (by rw [← v.width]; exact t) l b⟩

theorem bridge_initial {p : Peak A x K r y} {u : Peak X (x+d) L s y}
    (w : Virtual u W) (b : a < x) (l : y ≤ a)
    (h : Slide p.down u.down a d (x+1)) (pre : Same A X (a+1))
    (join : y = a → u.down L s y (y+d))
    {T : Table} (z : Same T u.down (x+d+1)) :
    Slide T w.peak.down (a+(x+d-y)) d (y+(x+d-y)+1) := by
  have e : y+(x+d-y) = x+d := by omega
  rw [e]
  have c : Same w.peak.down T (x+d+1) :=
    (w.peak.down_same.restrict w.old_end).trans (w.start.trans z.symm)
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · rw [e]
    apply initial_slide (c.restrict (Nat.le_succ _))
    intro k q i t
    have a' : ∀ {k q i}, i < y → (u.down k q i (y+d) ↔ u.down k q i y) := by
      intro k q i i'
      exact (shift_anchor h (by omega) i').trans ((p.down_same b).trans
        ((pre (Nat.lt_succ_self _)).trans (u.down_same (by omega : y < x+d)).symm))
    have d' := (w.shift (Tiles.initial _ _ _)).bridge (k:=k) (q:=q) u (join rfl)
      (Nat.le_refl _) a' (by simpa [border] using t : i < border (x+d) y 0)
    simp only [border,Nat.zero_mul,Nat.add_zero] at d'
    exact d'.trans (c (Nat.lt_succ_self _))
  · exact slide_initial c (by omega)

/-- Only information about the two relevant peaks and their seams. -/
def Outer (A X : Table) (a d : Nat) : Prop :=
  ∃ x y K r L s, ∃ p : Peak A x K r y, ∃ u : Peak X (x+d) L s y,
    A.n = x+1 ∧ X.n = x+d+1 ∧ a < x ∧ y ≤ a ∧ Same A X (a+1) ∧
    Slide p.down u.down a d (x+1) ∧ (y = a → u.down L s y (y+d))

theorem place_outer {p : Peak A x K r y} {u : Peak X (x+d) L s y}
    (av : A.n = x+1) (xw : X.n = x+d+1)
    (v : Virtual p V) (w : Virtual u W)
    (b : a < x) (l : y ≤ a) (h : Slide p.down u.down a d (x+1))
    (pre : Same A X (a+1)) (join : y = a → u.down L s y (y+d))
    (z : Same Y u.down (x+d+1)) (c : Slide V Y a d V.n) (yw : Y.n = V.n+d)
    (q : Peak Y (x+(x+d-y)) K (push a d (push y (x-y) r)) (x+d))
    (low : Slide p.down q.down y (x+d-y) (x+1)) :
    let f := Stretch.shift y (x+d-y)
    Rebase A Y f (a+1) ∧ Rebase X W f (a+1) ∧ Outer Y W (f a) d := by
  let e := x+d-y
  let f := Stretch.shift y e
  have av' : Slide A Y y e A.n := by
    rw [av]
    exact slide_earlier v.packed (by rw [← v.width]; exact c) l b
  have yv : Y.n = A.n+e := by rw [av,yw,v.width]; unfold e; omega
  have wx : W.n = X.n+e := by rw [xw,w.width]; unfold e; omega
  have r1 : Rebase A Y f (a+1) := slide_rebase av' yv (by omega) (by omega)
  have r2 : Rebase X W f (a+1) := slide_rebase (by rw [xw]; exact w.packed) wx
    (by omega) (by omega)
  have syw : Same Y W (x+d+1) := z.trans w.start.symm
  have old : Same Y W (f (y+1)) := by
    have t : f (y+1) = x+d+1 := by
      change push y e (y+1) = _
      rw [push_right _ (Nat.le_succ _)]; unfold e; omega
    rw [t]; exact syw
  have sa : Same Y W (f a+1) := by
    rw [← (Stretch.linear_shift y e).succ l]
    exact (slide_rebase av' yv (Nat.lt_succ_self y) (by omega)).same_tail
      (slide_rebase (by rw [xw]; exact w.packed) wx (Nat.lt_succ_self y) (by omega)) old pre
      (Nat.succ_le_succ l)
  have fq : f a = a+e := push_right _ l
  have fx : f (x+d) = x+e+d := by
    change push y e (x+d) = _
    rw [push_right _ (by omega : y ≤ x+d)]; omega
  have fy : f y = x+d := w.first
  have qz : Same q.down u.down (x+d+1) :=
    (q.down_same.restrict (by omega)).trans z
  have z' : Slide q.down w.peak.down (a+e) d (x+e+1) :=
    slide_cancel h low w.lowered l b (bridge_initial w b l h pre join qz)
  have pe : ∃ t : Peak W (f (x+d)) L (f s) (f y),
      Slide q.down t.down (a+e) d (x+e+1) ∧
      (x+d = a+e → t.down L (f s) (x+d) (x+d+d)) := by
    refine ⟨w.peak,z',?_⟩
    intro eq
    have gy : y = a := by unfold e at eq; omega
    have r := join gy
    have g := (w.lowered.image (bound r)).mpr r
    have h' : f (y+d) = x+d+d := by rw [add_on (Stretch.linear_shift _ _) (Nat.le_refl y) d,fy]
    have g' := Eq.mp (congrArg (fun i => w.peak.down L (f s) i (f (y+d))) fy) g
    exact Eq.mp (congrArg (fun j => w.peak.down L (f s) (x+d) j) h') g'
  rw [fx,fy] at pe
  obtain ⟨t,dn,jt⟩ := pe
  refine ⟨r1,r2,_,_,_,_,_,_,q,t,?_,?_,?_,?_,sa,?_,?_⟩
  · rw [yv,av];omega
  · rw [wx,xw];omega
  · rw [fq];omega
  · rw [fq];unfold e;omega
  · rw [fq]; exact dn
  · rw [fq]; exact jt

end OneY.Normalization.Table
