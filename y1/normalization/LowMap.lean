import Bridge

/-! # A grouped embedding when the two expanded blocks have different widths -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C X : Table} {x y K r L s n d : Nat}

/-- At copy b all positions of the narrower block are sent to the final
part of the wider block. At the next seam the extra columns can be
inserted before its endpoint without changing links from earlier blocks. -/
theorem low_map (p : Peak A x K r y) (u : Peak X (x+d) L s y)
    (link : u.down L s y (y+d)) (h : Slide p.down u.down y d (x+1))
    (pre : Same p.down u.down (y+1))
    (t : Tiles p.down B y x n) (c : Tiles u.down C y (x+d) n) :
    ∃ f : Stretch, Packed B C f (border x y n+1) ∧
      f (border x y n) = border (x+d) y n ∧ f.Linear (border x y n) ∧
      ∀ i, i < y → f i = i := by
  have yx := p.left
  induction n with
  | zero =>
    have w : border x y 0 = x := by simp [border]
    have v : border (x+d) y 0 = x+d := by simp [border]
    rw [w,v]
    refine ⟨Stretch.shift y d,?_,push_right _ (Nat.le_of_lt yx),
      (Stretch.linear_shift _ _).sub (Nat.le_of_lt yx), fun _ a => push_left _ a⟩
    apply Packed.same (h.congr t.start.symm) c.start.symm
    intro i l
    change push y d i < x+d+1
    unfold push; split <;> omega
  | succ n ih =>
    let z := border x y n
    let v := border (x+d) y n
    let b := (n+1)*(x-y)
    let e := (n+1)*(x+d-y)
    have eq : z = y+b := border_succ yx n
    have eq' : v = y+e := border_succ u.left n
    obtain ⟨g,gp,ge,gl,gs⟩ := ih (t.restrict (Nat.le_succ n)) (c.restrict (Nat.le_succ n))
    change g z = v at ge
    change g.Linear z at gl
    let f := (Stretch.shift v d).comp g
    have lin : f.Linear z := gl.comp (by rw [ge]; exact Stretch.linear_shift _ _)
    have a : f z = v+d := by change push v d (g z) = _; rw [ge,push_base]
    have s' : ∀ i, i < y → f i = i := by
      intro i l
      change push v d (g i) = _
      rw [gs i l,push_left _ (by omega : i < v)]
    have sq : f.comp (Stretch.shift y b) =
        (Stretch.shift y e).comp (Stretch.shift y d) :=
      bridge_square (by rw [← eq]; exact lin) (by rw [← eq,← eq']; exact a) s'
    have sl : Slide C C v d (v+1) := by
      apply initial_slide (Same.refl _ _)
      intro k q i l
      apply c.bridge u link (Nat.le_refl _) _ l
      intro k' q' i' a'
      exact (shift_anchor h (by omega) a').trans (pre (Nat.lt_succ_self _))
    have prev : Packed B C f (z+1) := Packed.comp gp sl (by
      intro i l
      rw [← ge]
      exact Nat.lt_succ_of_le (g.mono (Nat.le_of_lt_succ l)))
    have part := Packed.comp h (c.block (n+1) (Nat.le_refl _)) (by
      intro i l
      change push y d i < x+d+1
      unfold push; split <;> omega)
    rw [← sq] at part
    have full := (t.block (n+1) (Nat.le_refl _)).cancel_point part
      (Stretch.linear_shift _ _) (Nat.le_of_lt yx)
      (by change Packed B C f (push y b y+1); rw [push_base,← eq]; exact prev)
    have b' : border x y (n+1) = x+b := rfl
    have e' : border (x+d) y (n+1) = x+d+e := rfl
    rw [b',e']
    have lz : z ≤ x+b := by omega
    refine ⟨f,?_,?_,lin.sub lz,s'⟩
    · have qe : (Stretch.shift y b).up x = x+b := push_right _ (Nat.le_of_lt yx)
      rwa [qe] at full
    · rw [lin lz,a]; omega

end OneY.Normalization.Table
