import PeakSquare
import SplitControl

/-! # Projection patterns under changes of the surrounding prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {x y z K r L s a d : Nat} {f : Stretch}

/-- A projection with the specific active rows still visible. This keeps
exactly the row data which have to be checked after a prefix change. -/
structure Pattern (p : Peak A x K r y) (u : Peak X (x+d) L s z) (a : Nat) : Prop where
  left : A.n = x+1
  right : X.n = x+d+1
  cut : a < x
  pre : Same X A (a+1)
  lowered : Slide p.down u.down a d (x+1)
  pos : z = push a d y ∨ (y = a ∧ z = a)
  join : y = a → z = a → u.down L s a (a+d)

theorem make_projected {j : Nat} (p : Peak A x K r y) (u : Peak X j L s z) (q : j = x+d)
    (av : A.n = x+1) (xw : X.n = j+1) (ax : a < x) (pre : Same X A (a+1))
    (slide : Slide p.down u.down a d (x+1))
    (pos : z = push a d y ∨ (y = a ∧ z = a))
    (join : y = a → z = a → u.down L s a (a+d)) : Projected A X a d := by
  subst j
  rcases pos with b|⟨b,c⟩
  · subst z
    rcases Nat.lt_or_ge y a with l|l
    · have t : push a d y = y := push_left _ l
      left
      refine ⟨x,y,K,r,L,s,p,?_⟩
      revert u
      rw [t]
      intro v h _
      exact ⟨v,av,xw,ax,Nat.le_of_lt l,pre.symm,h,fun z => False.elim (Nat.ne_of_lt l z)⟩
    · exact .inr ⟨x,y,K,r,L,s,p,u,av,xw,ax,l,pre.symm,slide⟩
  · subst y; subst z
    exact .inl ⟨x,a,K,r,L,s,p,u,av,xw,ax,Nat.le_refl _,pre.symm,slide,fun _ => join rfl rfl⟩

variable {p : Peak A x K r y} {u : Peak X (x+d) L s z}

theorem Pattern.move (h : Pattern p u a)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d)
    (pair : PairRows B Y f a d K r y L s z) (dp : 0 < d) :
    Projected B Y (f a) d := by
  have ax := h.cut
  have ax' : a+1 ≤ x+d := by omega
  have fx := add_on l (Nat.le_of_lt ax) d
  refine make_projected (b.peak ax p) (c.peak ax' u) fx (b.end_eq ax h.left)
    (c.end_eq ax' h.right) (f.strict ax) pre (square_down p u b c l pre ax h.lowered
      pair h.pos dp gap h.pre) ?_ ?_
  · rcases h.pos with t|⟨t,w⟩
    · exact .inl ((congrArg f.up t).trans (commute_up l _ _))
    · exact .inr ⟨congrArg f.up t,congrArg f.up w⟩
  · intro y' z'
    have z₀ := h.join (f.injective y') (f.injective z')
    have z₁ := (c.injects.both_down u (c.peak ax' u) rfl).apply z₀
    rw [add_on l (Nat.le_refl _) d] at z₁
    exact z₁

theorem Pattern.equal_after (h : Pattern p u a) (ctrl : Controlled A X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d)
    (pair : PairRows B Y f a d K r y L s z) (dp : 0 < d) :
    Y.rho = B.rho := (h.move b c l pre gap pair dp).equal (ctrl.change b c l)

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Pattern.equal_after
