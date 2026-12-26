import ScaleExtended

/-!
The attached child travels with the duplicate witness, leaving the original branch free for the suffix.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B S F X D Y T V W Z : Table} {a x m n i j y c r s t b : Nat}
  {K L J M : Addr} {u : Gate A} {p : Plan u}
open OneY.Normalization (push pull push_strict pull_push)

/-- An independently insertable prefix containing the copy of X,
including the auxiliary last child. -/
def Sample (B X : Table) (c : Nat) :=
  ∃ V, Credit B V (c+1) ∧ Same V B (c+1+1) ∧ ShiftCover X V c 1

theorem Sample.extra {m : Nat} (h : Available B Z m j)
    (w : c+1 < m) (z : Touch B (c+1) (m+1)) :
    ∃ V, Credit B V (c+1) ∧ Same V B (c+1+1) ∧ Same V Z Z.n ∧
      V.n = Z.n+1 ∧ ∀ {M i}, i < m → B M i m → V M i Z.n := by
  obtain ⟨R,d,b,n,g,l⟩ := h.credit
  have v := z.bound
  have u := h.path.lt
  have t := z.map b.rebase.injects
  change Touch R (push m _ _) (push m _ _) at t
  rw [push_left w,push_right (Nat.le_succ _),show m+1+d = m+d+1 by omega] at t
  have e := t.bound
  refine ⟨_,Credit.extra b (Nat.le_of_lt w) l t,
    ((take_same _ _).restrict (by omega : c+1+1 ≤ m+d+1)).trans (b.same.restrict w),?_,?_,?_⟩
  · rw [n,← g]
    exact ((take_same _ _).restrict (Nat.le_succ _)).trans (take_same _ _).symm
  · rw [take_n];omega
  · intro M i l' a'
    rw [n]
    have h' := (b.early_bit l').mpr a'
    rw [push_at] at h'
    exact take_bit.mpr ⟨Nat.lt_succ_self _,h'⟩

theorem Scene.apply_spacer {d e : Nat} {P : Scene d e}
    (p : Plan u) (h : Extended u p.F T) (g : Extended u X Z)
    (t : P.lhs = T) (s : Same u.X X (u.anchor+1)) (v : Unrestricted p.F X u.a u.d)
    (q : P.a < u.a) (r : ShiftCover Z P.rhs P.a 1)
    (hit : Touch P.rhs P.a (P.a+1)) (sup : Supports P P.rhs 1) : P.A.rho ≤ P.B.rho := by
  let I : Scene (p.F.n-(u.a+1)) (X.n-(u.a+1)) := ⟨u.childTable,T,Z,u.a,h.ins,g.ins⟩
  have left : I.lhs = p.F := h.prefix
  have right : I.rhs = X := g.prefix
  have cv : Unrestricted I.lhs I.rhs I.a u.d := by rw [left,right];exact v
  refine via_spacer cv ?_ q t.symm r hit sup
  intro k z
  rw [right]
  exact (s (Nat.lt_succ_self _)).mp (twig.uses (used_iff.mp z))

theorem Plan.spaced (p : Plan u) (e : Division A B c L j)
    (ca : c < u.a) (l : u.last ≤ j) (h : Extended u p.F T) (o : Ordered T)
    (g : Extended u X Z) (v : Unrestricted p.F X u.a u.d)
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
  · rw [pv,pa]; exact q
  · rw [pv,pa];exact touch ((pre (Nat.lt_succ_self _)).mpr e.link)
  apply Scene.Supports.all
  intro k y
  have a := Scene.used_iff.mp y
  unfold Scene.m at a;rw [pa,ps] at a
  rw [pa,pv]
  exact (pre (Nat.lt_succ_self _)).mpr (e.support a)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.spaced
