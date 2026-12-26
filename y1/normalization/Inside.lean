import Controlled
import Lower

/-! # Upper bounds at the front seam and for inside roots -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A X : Table} {x y z K r L s a d : Nat}

/-- The lowered diagram determines all children. For an inside root the
same initial slide relates every pair of corresponding children. -/
theorem Holds.inside (h : Holds A X a d)
    (p : Peak A x K r y) (w : A.n = x+1)
    (u : Peak X (x+d) L s (push a d y)) (t : X.n = x+d+1)
    (ax : a < x) (ay : a ≤ y) (z : Slide p.down u.down a d (x+1)) :
    X.rho ≤ A.rho := by
  let f := Stretch.shift a d
  have fx : f x = x+d := push_right _ (Nat.le_of_lt ax)
  suffices ∀ (u' : Peak X (f x) L s (f y)), X.n = f x+1 →
      Slide p.down u'.down a d (x+1) → X.rho ≤ A.rho by
    revert u
    rw [← fx]
    intro p' g
    exact this p' (by rwa [fx]) g
  intro u' t' z'
  have l : f.Linear y := (Stretch.linear_shift _ _).sub ay
  apply le_of_children
  intro E e
  obtain ⟨n,C,c,ec,j⟩ := u'.at_end t' e
  obtain ⟨U,b,r',B,r₀,b'⟩ := p.move w n
  have g := border_ge x y n
  have m : border (f x) (f y) n = border x y n+d :=
    (linear_border l p.left _).symm.trans (push_right _ (by omega : a ≤ border x y n))
  have v := e.same t'
  apply h b (by omega) (v.restrict (by omega))
  rw [r']
  apply Packed.same (((r₀.exact p u' l z' c).restrict (Nat.le_succ _)).congr b'.symm) j.symm
  intro i hi
  rw [← linear_border l p.left n]
  exact f.strict hi

theorem Holds.seam (h : Holds A X a d)
    (p : Peak A x K r y) (w : A.n = x+1)
    (u : Peak X (x+d) L s z) (ax : a < x) (b : Slide p.down u.down a d (x+1)) :
    u.down.rho < A.rho := by
  obtain ⟨C,c,l,Y,v,g⟩ := p.move w 1
  have sl : x+1 ≤ C.n := by rw [l]; have := p.left; simp only [border,Nat.one_mul]; omega
  have same : Same C p.down (x+1) := (g.restrict (by omega)).trans v.start
  obtain ⟨E,e,t,ew⟩ := extend_slide (d:=d) ((shift_same b (by omega)).trans (same.symm.restrict (by omega))) (by omega : a < C.n-1)
    (fun {_k _q _i} r => (shift_anchor b (by omega) r).trans (same (Nat.lt_succ_of_lt ax)).symm)
  have ns : C.n-1+1 = C.n := by omega
  rw [ns] at t
  have ex := slide_same b ((t.restrict sl).congr same) ax e.symm
  have v := h c (by omega) (e.trans (u.down_same.restrict (by omega))) t
  exact lt_of_le_of_lt (ex.symm.le (by omega) u.down_n) v

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Holds.inside
