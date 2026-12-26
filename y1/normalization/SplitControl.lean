import AlignPeak
import Upper

/-! # A high branch controls an adjacent split without an auxiliary limit construction -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {F X G : Table} {x y K r L s a b : Nat}

/-- The new anchor is an adjacent copy of the old column as far as all
earlier addresses are concerned. Its edge to the old column is weaker
than some bit seen at the witness b. -/
theorem split_route (p : Peak G b K r a) (pre : Same X G (a+1))
    (col : ∀ {k q i}, i < a → (X k q i (a+1) ↔ X k q i a))
    (weak : ¬ X K r a (a+1)) : Route X p.down a 1 b := by
  let f : Nat → Nat := fun i => if i ≤ a then i else b
  have ab := p.left
  have g : ∀ {i}, i ≤ a → f i = i := fun l => if_pos l
  have fb : f (a+1) = b := if_neg (by omega)
  refine ⟨f,fb,fun _ e => g (Nat.le_of_lt_succ e),?_,?_⟩
  · intro i j l u
    unfold f; split <;> split <;> omega
  intro k q i j l e
  have ij := lt e
  have qi := le e
  rw [g (by omega : q ≤ a),g (by omega : i ≤ a)]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|t
  · subst j; rw [fb]
    rcases Nat.eq_or_lt_of_le (by omega : i ≤ a) with rfl|u
    · have z := lower_of_absent e p.bit pre weak
      exact p.persist (lift_lower e p.bit pre (by omega)) (by omega)
    · exact (p.left_iff u).mpr ((pre (Nat.lt_succ_self _)).mp ((col u).mp e))
  · rw [g (Nat.le_of_lt_succ t)]
    exact (p.down_same (by omega : j < b)).mpr ((pre t).mp e)

/-- An ordinary one-column split is a special case of the general
controller estimate. The witness may be the last column, as long as
the high bit and the path to the active root survive lowering. -/
theorem split_control (p : Peak F x L s y) (w : F.n = x+1)
    (pre : Same F X (a+1)) (col : ∀ {k q i}, i < a → (X k q i (a+1) ↔ X k q i a))
    (dx : a+1 < X.n) (high : p.down K r a b) (weak : ¬ X K r a (a+1))
    (cut : Touch F b x ∨ (b = x ∧ Touch p.down y x)) :
    Controlled F X a 1 := by
  have ab := lt high
  have bx := bound high
  rw [p.down_n] at bx
  have z : (p.down.take (b+1)).n = b+1 := by rw [take_n,p.down_n,Nat.min_eq_left (by omega)]
  obtain ⟨G,v,c,q,t⟩ := select_peak z (take_bit.mpr ⟨Nat.lt_succ_self _,high⟩)
  have cap : Desc G F := by
    have n := desc_prefix (p.desc w) (by rw [p.down_n]; omega : b+1 ≤ p.down.n)
    rcases t with rfl|t
    · exact n
    · exact Relation.TransGen.trans t n
  have init : Same F G b := ((p.down_same.symm.restrict (by omega)).trans
      ((take_same _ _).symm.restrict (by omega))).trans c.symm
  have u := Supply.of_desc (p:=p) cap (by omega : b ≤ G.n) init w cut
  have e := split_route q (pre.symm.trans (init.restrict ab)) col weak
  apply u.via q v ab (Nat.le_refl _) dx (Tiles.initial q.down a b)
  simpa [border] using e

theorem Route.anchor {V : Table} {d : Nat} (r : Route X G a d x)
    (t : Same V G (x+1)) (l : a ≤ x) : Anchor X V a d (x-a) := by
  obtain ⟨f,e,p,h,g⟩ := r
  refine ⟨f,by omega,fun _ l => p _ (Nat.lt_succ_of_lt l),h,?_⟩
  intro k q i j u z
  have j' : f j ≤ x := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with b|b
    · rw [b,e]
    · have := h b (Nat.le_refl _); omega
  exact (t (Nat.lt_succ_of_le j')).mpr (g u z)

theorem split_high (p : Peak F x K r a) (w : F.n = x+1)
    (pre : Same F X (a+1)) (col : ∀ {k q i}, i < a → (X k q i (a+1) ↔ X k q i a))
    (weak : ¬ X K r a (a+1)) (wide : X.n = F.n+1) (t : Slide F X a 1 F.n) :
    X.rho = F.rho := by
  obtain ⟨V,v⟩ := p.virtual_exists
  have q := (split_route p pre.symm col weak).anchor v.start (Nat.le_of_lt p.left)
  have l := p.left
  have v' : Slide F V a (x-a) F.n := by rw [w]; exact v.packed
  have r' := q.use (Same.refl _ _) t v' (Same.refl _ _) wide
    (by rw [v.width,w]; omega) (by omega)
  refine le_antisymm (le_trans r'.le (le_of_eq (v.equal w))) ?_
  apply Into.le
  apply Packed.into t (Nat.le_refl _)
  intro i h
  change push a 1 i < X.n
  unfold push; split <;> omega

/-- The seam equations that suffice for the ordinary branch of either
a block projection or a split. -/
def Projected (F X : Table) (a d : Nat) : Prop :=
  Outer F X a d ∨
  ∃ x y K r L s, ∃ p : Peak F x K r y, ∃ u : Peak X (x+d) L s (push a d y),
    F.n = x+1 ∧ X.n = x+d+1 ∧ a < x ∧ a ≤ y ∧ Same F X (a+1) ∧
      Slide p.down u.down a d (x+1)

theorem Projected.equal {d : Nat} (p : Projected F X a d) (h : Controlled F X a d) :
    X.rho = F.rho := by
  rcases p with p|⟨x,y,K,r,L,s,p,u,w,w',b,l,t,z⟩
  · exact p.equal h
  · exact (h.base (by omega) (by omega) t).inside_equal p w u w' b l z

theorem split_equal (p : Peak F x L s y) (w : F.n = x+1)
    (pre : Same F X (a+1)) (col : ∀ {k q i}, i < a → (X k q i (a+1) ↔ X k q i a))
    (dx : a+1 < X.n) (high : p.down K r a b) (weak : ¬ X K r a (a+1))
    (cut : Touch F b x ∨ (b = x ∧ Touch p.down y x)) (h : Projected F X a 1) :
    X.rho = F.rho := h.equal (split_control p w pre col dx high weak cut)

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.split_control
#print axioms OneY.Normalization.Table.split_high
#print axioms OneY.Normalization.Table.split_equal
