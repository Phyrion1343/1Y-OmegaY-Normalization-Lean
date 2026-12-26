import ScaleAdopt

/-!
The prefix available for duplication can end before the last high branch, or exactly at its lowered final column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
namespace Division

theorem before (d : Division A B a J x) (l : a < j) (u : j < x) :
    ∃ V, ShiftCover (A.take (j+1)) V a 1 ∧ Available B V (a+1) (j+1) := by
  refine ⟨_,d.move (Nat.le_of_lt l) u,Available.more d.valid rfl ?_ (d.path (by omega) u)⟩
  exact (d.path l (by omega)).change (take_same _ _) (Nat.lt_succ_self _)

theorem behind (d : Division A B a J x) (p : Peak (A.take (x+1)) x K y)
    (l : Touch p.down a x) :
    ∃ V, ShiftCover p.down V a 1 ∧ Available B V (a+1) (x+1) := by
  obtain ⟨M,i,b,u⟩ := d.lower p
  have w := d.size
  have h := l.map u.inc
  change Touch _ (push a 1 a) (push a 1 x) at h
  rw [push_at,push_right (Nat.le_of_lt d.left)] at h
  exact ⟨_,u,Available.less rfl (by rw [take_n,d.width];omega) (d.valid.take _) b h⟩

theorem provision (d : Division A B a J x) (h : Available B V (a+1) (j+1)) :
    Secured B V (a+1) a 1 := by
  have l := h.path.lt
  exact .inl (fun v => (h.common l).mpr (d.support v))

end Division

theorem Available.retain (h : Available B V (a+1) j) (d : Division A B a J x)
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

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Available.retain
