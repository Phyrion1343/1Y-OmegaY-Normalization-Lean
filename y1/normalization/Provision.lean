import Adopt
import Plain

/-! # Permissible copies of a split prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat} {V W : Table}

namespace Division

theorem before (d : Division A B a H g x) (l : a < j) (u : j < x) :
    ∃ V, ShiftCover (A.take (j+1)) V a 1 ∧ Available B V (a+1) (j+1) := by
  refine ⟨_,d.move (Nat.le_of_lt l) u,Available.more d.valid rfl ?_ (d.path (by omega) u)⟩
  exact (d.path l (by omega)).change (take_same _ _) (Nat.lt_succ_self _)

theorem behind (d : Division A B a H g x) (p : Peak (A.take (x+1)) x K r y)
    (l : Touch p.down a x) :
    ∃ V, ShiftCover p.down V a 1 ∧ Available B V (a+1) (x+1) := by
  obtain ⟨k,q,i,b,u⟩ := d.lower p
  have w := d.size
  have h := l.map u.inc
  change Touch _ (push a 1 a) (push a 1 x) at h
  rw [push_base,push_right _ (Nat.le_of_lt d.left)] at h
  exact ⟨_,u,Available.less rfl (by rw [take_n,d.width];omega) (d.valid.trim _) b h⟩

theorem provision (d : Division A B a H g x) (h : Available B V (a+1) (j+1)) :
    Secured B V (a+1) a 1 := by
  have l := h.path.lt
  exact .inl (fun v => (h.common l).mpr (d.support v))

end Division

theorem Available.retain (h : Available B V (a+1) j) (d : Division A B a H g x)
    (p : Paste B F W (a+1)) (o : Ordered W)
    (u : ∀ {n} (P : Scene (F.n-(a+1)) n), P.S = B → P.a = a → P.lhs = F →
        P.rhs = V → P.Proper → P.A.rho ≤ P.B.rho) :
    W.rho = A.rho := by
  have w := p.ins.size
  have c : Credit B V (a+1+0) := h.credit
  refine Eq.trans (c.retain (.id w) p.ins ?_ ?_) d.rank
  · rw [p.prefix,Nat.add_zero]
    have v : (B.take (a+1)).n = a+1 := Nat.min_eq_left w
    apply Uniform.initial _ (by rw [v];exact p.size)
    rw [v]
    exact (take_same _ _).trans (p.ins.same.symm.trans (p.start.restrict p.size))
  intro e P s z j' t
  apply u P s z (by unfold Scene.lhs Scene.m;rw [z,j',p.prefix]) t
  refine ⟨by rw [j'];exact o,P.right.paste_ordered (by rw [s];exact d.valid)
    (show Ordered P.rhs by rw [t];exact h.ordered) ?_⟩
  change Accept P.S P.rhs P.m
  unfold Scene.m;rw [s,t,z]
  exact Available.accept (d:=0) h (.id w) d.valid

end OneY.Normalization.Table
