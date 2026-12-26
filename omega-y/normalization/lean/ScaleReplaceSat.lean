import ScaleSpliceProxy

/-!
A saturated return in the presence of a high suffix reference can be removed. Use the old address as a proxy under a bounded insert, and then the shifted front as an upper bound.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {m n d : Nat} {f g : ℕ → ℕ}
namespace Scene
variable {P Q R : Scene m n}
variable {x : ℕ} {K : Addr} {p : Peak P.rhs x K P.a}

theorem finish_splice {C : Table} (l : Ins Q.S C Q.m m)
    (a' : Nat) (eq : a' = Q.a) (v : Peak Q.rhs x K a')
    (cap : Controlled Q.rhs Q.lhs a' d) (rows : Supports Q Q.lhs d) (ax : a' < x)
    (w : Q.rhs.n = x+1) (len : (Q.useLeft l).lhs.n = x+d+1)
    (sm : Same (Q.useLeft l).lhs Q.lhs (x+d))
    (sl : Slide v.down (Q.useLeft l).lhs a' d (x+1)) (hit : Touch Q.lhs a' (a'+d)) :
    C.rho ≤ Q.B.rho := by
  subst a'
  have same := sm.restrict (show Q.a+d+1 ≤ x+d by omega)
  have ln : Q.lhs.n = x+d+1 := Q.lenL.trans (((Q.useLeft l).lenL).symm.trans len)
  exact (Q.useLeft l).shifted (cap.swap_target (by rw [ln];omega) same) v w ax (hit.change same (Nat.lt_succ_self _)) len sl
    (rows.replace_seam l v ax sm len sl)

theorem local_remedy (t : Saturated p P.lhs d)
    (ctrl : Controlled P.rhs P.lhs P.a d) (sup : Robust P P.lhs d)
    {c : Nat} (guard : Guard P K c) :
    Remedy P.A P.B K.q K := by
  let f := push K.q 1
  obtain ⟨Q,h⟩ := pin_exists guard.lt ((P.rightS.loc guard.lt).mp (loc (root p.bit)))
  have b : Rebase P.rhs Q.rhs f (P.a+1) := h.maps.right
  have z : Rebase P.lhs Q.lhs f (P.a+1) := h.maps.left
  have lin : Linear f P.a := h.maps.linear
  have eq : f P.a = Q.a := h.anchor
  have pre : Same Q.lhs Q.rhs (f P.a+1) := by rw [eq];exact Q.leftS.trans Q.rightS.symm
  have s := t.after b z lin pre (h.gap t.link)
  have cap := ctrl.change b z lin
  have rows := (h.robust t.link sup).supports
  obtain ⟨T,len,sm,sl⟩ := s.replace
  have ax : f P.a < f x := h.common.moved.mono p.left
  have a' : Q.m ≤ f x+d := by change Q.a+1 ≤ _;omega
  have w : T.n = Q.m+m := len.trans (s.right.symm.trans Q.lenL)
  obtain ⟨C,l,e⟩ := replace_left ((sm.restrict a').trans Q.leftS) w
  subst T
  have g : Q.rhs K K.q (f K.q) := by
    have g' : f K.q < Q.rhs.n := by
      rw [s.left]
      exact Nat.lt_succ_of_lt (h.common.moved.mono (Nat.lt_of_le_of_lt p.root_le p.left))
    exact take_bit.mpr ⟨by rwa [Q.lenR] at g',by rw [show f K.q = K.q+1 from push_at _ _];exact h.right.link⟩
  have pr := t.proxy (b:=b) z lin g s sm sl
  have lower : P.A.rho ≤ C.rho :=
    h.weaken guard t.active (by unfold Scene.m;have := t.positive;omega) t.right l
      (by rw [← lin.add p.left.le d] at sm; exact sm) pr
  have upper := finish_splice l _ eq (b.peak p.left p) cap rows ax s.left len sm sl ⟨_,s.link⟩
  exact ⟨Q.B,h.right.moved,h.right.same.symm,h.right.cap,le_trans lower upper⟩

theorem on_position (a' : Nat) (eq : a' = Q.a) (v : Peak Q.rhs x K a')
    (t : Saturated v Q.lhs d) (ctrl : Controlled Q.rhs Q.lhs a' d)
    (sup : Robust Q Q.lhs d) {c : Nat} (guard : Guard Q K c) :
    Remedy Q.A Q.B K.q K := by
  subst a'
  exact local_remedy t ctrl sup guard

theorem saturated_le (t : Saturated p P.lhs d) (ctrl : Controlled P.rhs P.lhs P.a d)
    (sup : Robust P P.lhs d) (proper : Proper P) (high : High P K.q K) :
    P.A.rho ≤ P.B.rho := by
  apply high.compare
  refine ⟨proper,valid p.bit,pos p.bit,rfl,p.root_le.trans_lt (Nat.lt_succ_self _),?_⟩
  intro Q f c w v
  have j := w.maps
  have pre := w.window.same.symm
  have sat := t.after j.right j.left j.linear pre (sup.supports.within w Q.rightS)
  rw [← Addr.q_map (f:=f) (pos p.bit)]
  exact on_position _ j.at_a _ sat (ctrl.change j.right j.left j.linear)
    (sup.walk w (bound t.link)) v

theorem saturated_equal (t : Saturated p P.lhs d)
    (ctrl : Controlled P.rhs P.lhs P.a d) (sup : Robust P P.lhs d)
    (proper : Proper P) (high : High P K.q K)
    (lower : Direct p P.lhs P.a d) : P.A.rho = P.B.rho := by
  refine le_antisymm (saturated_le t ctrl sup proper high) ?_
  apply P.swap.compare
  intro Q f w
  have b := w.maps
  exact lower.after b.left b.right b.linear w.window.same p.left t.positive t.left
    t.before t.slide (sup.supports.swap.within w Q.leftS) ⟨_,t.link⟩

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.saturated_equal
