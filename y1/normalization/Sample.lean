import Extended

/-! # Proving the last-child comparison with a duplicate as witness -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V W : Table} {u : Gate A} {p : Plan u} {c L s j a K r k q x : Nat} {D F X T Z S : Table} {i t b : Nat}

/-- An independently insertable prefix containing the copy of X,
including the auxiliary last child. -/
def Sample (B X : Table) (c : Nat) :=
  ∃ V, Credit B V (c+1) ∧ Same V B (c+1+1) ∧ ShiftCover X V c 1

theorem Sample.extra {m : Nat} (h : Available B Z m j)
    (w : c+1 < m) (z : Touch B (c+1) (m+1)) :
    ∃ V, Credit B V (c+1) ∧ Same V B (c+1+1) ∧ Same V Z Z.n ∧
      V.n = Z.n+1 ∧ ∀ {k q i}, i < m → B k q i m → V k q i Z.n := by
  obtain ⟨R,d,b,n,g,l⟩ := h.credit
  have v := z.bound
  have u := h.path.lt
  have t := z.map b.rebase.injects
  change Touch R (push m _ _) (push m _ _) at t
  rw [push_left _ w,push_right _ (Nat.le_succ _),show m+1+d = m+d+1 by omega] at t
  have e := t.bound
  refine ⟨_,Credit.extra b (Nat.le_of_lt w) l t,
    ((take_same _ _).restrict (by omega : c+1+1 ≤ m+d+1)).trans (b.same.restrict w),?_,?_,?_⟩
  · rw [n,← g]
    exact ((take_same _ _).restrict (Nat.le_succ _)).trans (take_same _ _).symm
  · rw [take_n];omega
  · intro k q i l' a'
    rw [n]
    have h' := (b.early_bit l').mpr a'
    rw [push_base] at h'
    exact ⟨Nat.lt_succ_self _,h'⟩

theorem Scene.apply_spacer {d e : Nat} {P : Scene d e}
    (p : Plan u) (h : Extended u p.F T) (g : Extended u X Z)
    (t : P.lhs = T) (s : Same u.X X (u.anchor+1)) (v : Covered p.top X u.a u.d)
    (q : P.a < u.a) (r : Stage P Z) : P.A.rho ≤ P.B.rho := by
  let I : Scene (p.F.n-(u.a+1)) (X.n-(u.a+1)) := ⟨u.childTable,T,Z,u.a,h.ins,g.ins⟩
  have left : I.lhs = p.F := h.prefix
  have right : I.rhs = X := g.prefix
  have cv : ∃ b : Peak I.lhs u.x p.K p.r p.y, Covered b I.rhs I.a u.d := by
    rw [left,right];exact ⟨_,v⟩
  obtain ⟨b,cov⟩ := cv
  refine via_spacer cov u.offset ?_ q t.symm r
  intro k q' z
  rw [right]
  exact (s (Nat.lt_succ_self _)).mp (twig.uses (used_iff.mp z))

theorem Plan.spaced (p : Plan u) (e : Division A B c L s j)
    (ca : c < u.a) (l : u.last ≤ j) (h : Extended u p.F T) (o : Ordered T)
    (g : Extended u X Z) (v : Covered p.top X u.a u.d)
    (common : Same u.X X (u.anchor+1)) (z : Sample B Z c) :
    ∃ W, Paste B T W (c+1) ∧ Change A W u.x := by
  obtain ⟨W,b,o',w,w'⟩ := p.append_split e ca l h o
  obtain ⟨V,cr,pre,q⟩ := z
  have t := b.ins.size
  have m : Credit B V (c+1+0) := cr
  refine ⟨W,b,o',w,w',Eq.trans (m.retain (.id t) b.ins ?_ ?_) e.rank⟩
  · rw [b.prefix,Nat.add_zero]
    have r : (B.take (c+1)).n = c+1 := Nat.min_eq_left t
    apply Uniform.initial _ (by rw [r];exact b.size)
    rw [r]
    exact (take_same _ _).trans (b.ins.same.symm.trans (b.start.restrict b.size))
  intro n P ps pa pw pv
  have r : P.lhs = T := by unfold Scene.lhs Scene.m;rw [pa,pw,b.prefix]
  apply Scene.apply_spacer p h g r common v (by rw [pa];exact ca)
  have nn := Extended.len' g
  have size := g.size
  have same : Same Z T (u.a+1) := g.ins.pair h.ins
  refine ⟨by unfold Scene.m;rw [pa];omega,?_,.inr ⟨by rw [pa,pv];exact q,?_⟩⟩
  · unfold Scene.m;rw [pa,r];exact same.restrict (by omega)
  left
  intro k q' y
  have a := Scene.used_iff.mp y
  unfold Scene.m at a;rw [pa,ps] at a
  rw [pa,pv]
  exact (pre (Nat.lt_succ_self _)).mpr (e.support a)

end OneY.Normalization.Table
