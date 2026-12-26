import Inside
import OuterCycle

/-! # The outer-root upper bound by induction on the probe number -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A X V Y : Table} {x y K r L s a d : Nat}

theorem placed_le {p : Peak A x K r y} {u : Peak X (x+d) L s y}
    (av : A.n = x+1) (v : Virtual p V) (b : a < x)
    (z : Same Y u.down (x+d+1)) (yw : Y.n = V.n+d)
    (q : Peak Y (x+(x+d-y)) K (push a d (push y (x-y) r)) (x+d))
    (low : Slide v.peak.down q.down a d V.n) (h : Holds A X a d) :
    Y.rho ≤ A.rho := by
  have keep : Holds V Y a d := by
    intro U E e t w j
    rw [v.equal av]
    exact h (v.shift_step av e) t (w.trans ((z.restrict (by omega)).trans
      (u.down_same.restrict (by omega)))) j
  have yt := p.left
  let f := Stretch.shift y (x-y)
  have eqx : x+(x+d-y) = f x+d := by
    change _ = push y (x-y) x+d
    rw [push_right _ (Nat.le_of_lt yt)]; omega
  have eqy : x+d = push a d (f y) := by
    rw [show f y = x from v.first,push_right _ (Nat.le_of_lt b)]
  have t : ∃ q' : Peak Y (f x+d) K (push a d (push y (x-y) r)) (push a d (f y)),
      Slide v.peak.down q'.down a d V.n := by
    rw [← eqx,← eqy]; exact ⟨q,low⟩
  obtain ⟨q',low'⟩ := t
  have fx : V.n = f x+1 := v.last
  rw [fx] at low'
  have f₁ : x < f x := v.old_end
  have f₂ : a ≤ f y := by rw [show f y = x from v.first]; omega
  rw [← v.equal av]
  exact keep.inside (x:=f x) (y:=f y) v.peak fx q' (by omega) (by omega) f₂ low'

theorem Outer.upper (h : Outer A X a d) (ctrl : Controlled A X a d) :
    X.rho ≤ A.rho := by
  apply le_of_probes
  intro n
  induction n generalizing A X a with
  | zero =>
    obtain ⟨x,y,K,r,L,s,p,u,av,xw,b,l,pre,g,j⟩ := h
    obtain ⟨W,w⟩ := u.virtual_exists
    rw [probe,(Opened.copy xw u w).eq.1]
    exact (ctrl.base (by omega) (by omega) pre).seam p av u b g
  | succ n ih =>
    obtain ⟨x,y,K,r,L,s,p,u,av,xw,b,l,pre,g,j⟩ := h
    obtain ⟨V,v⟩ := p.virtual_exists
    obtain ⟨W,w⟩ := u.virtual_exists
    rw [probe,(Opened.copy xw u w).eq.2]
    obtain ⟨Y,z,c,yw⟩ := place_virtual p u v b g
    obtain ⟨q,low,t⟩ := placed_peak v c l b
    obtain ⟨r₀,r₁,o⟩ := place_outer av xw v w b l g pre j z c yw q t
    exact lt_of_lt_of_le (ih o (ctrl.change r₀ r₁ ((Stretch.linear_shift _ _).sub l)))
      (placed_le av v b z yw q low (ctrl.base (by omega) (by omega) pre))

open CopyCoordinates

theorem slide_lower (p : Peak A x K r y) (u : Peak X (x+d) L s y)
    (av : A.n = x+1) (xw : X.n = x+d+1)
    (b : a < x) (l : y < a) (h : Slide p.down u.down a d (x+1)) : A.rho ≤ X.rho := by
  let C : Context := ⟨y,x,p.left⟩
  let D : Context := ⟨y,x+d,u.left⟩
  have m : Matched C D (push a d) :=
    ⟨push_left _ l,push_right _ (Nat.le_of_lt b),fun e _ => push_strict _ _ e⟩
  apply le_of_children
  intro E e
  obtain ⟨n,B,t,v,q⟩ := p.at_end av e
  obtain ⟨F,c,w,Y,g,j⟩ := u.move xw n
  have z := m.all_bands (fun ⦃_ _ _ _⦄ w' e' => (shift_image h w').mpr e') t g
  suffices Into E F from lt_of_le_of_lt this.le (step_lt c)
  refine ⟨Matched.image C D (push a d),fun i => ?_,fun t _ => m.strict t,?_⟩
  · rw [w]; rw [v] at i; exact m.bound i
  · intro k q' i a l₀ y₀
    rw [v] at l₀
    exact (j (m.bound l₀)).mpr (z (Nat.lt_succ_of_lt l₀) ((q l₀).mp y₀))

theorem Outer.equal (h : Outer A X a d) (ctrl : Controlled A X a d) :
    X.rho = A.rho := by
  refine le_antisymm (h.upper ctrl) ?_
  obtain ⟨x,y,K,r,L,s,p,u,av,xw,b,l,pre,g,j⟩ := h
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact low_le p u av xw (j rfl) g ((p.down_same.restrict b).trans
      (pre.trans (u.down_same.symm.restrict (by omega))))
  · exact slide_lower p u av xw b l g

theorem Holds.inside_equal (h : Holds A X a d)
    (p : Peak A x K r y) (av : A.n = x+1)
    (u : Peak X (x+d) L s (push a d y)) (xw : X.n = x+d+1)
    (b : a < x) (l : a ≤ y) (g : Slide p.down u.down a d (x+1)) :
    X.rho = A.rho := by
  refine le_antisymm (h.inside p av u xw b l g) ?_
  let f := Stretch.shift a d
  have fx : f x = x+d := push_right _ (Nat.le_of_lt b)
  revert u xw
  rw [← fx]
  intro q w t
  exact aligned_le (f:=f) p q av w ((Stretch.linear_shift _ _).sub l) t

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Outer.equal
#print axioms OneY.Normalization.Table.Holds.inside_equal
