import ScaleCloneCap

/-!
Pin both private prefixes at the same address. Missing local addresses are protected when the pin is below the active link.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {d e : Nat} {f g : ℕ → ℕ}
namespace Scene
variable {P Q R : Scene d e}
variable {r n c : ℕ} {K L : Addr}
local notation "π₁" => push r 1
local notation "ρ₁" => push (r+1) 1

structure Pinned (P Q : Scene d e) (r : ℕ) (K : Addr) : Prop where
  early : r < P.m
  anchor : push r 1 P.a = Q.a
  common : Clone P.S Q.S r K
  left : Clone P.A Q.A r K
  right : Clone P.B Q.B r K

theorem pin_exists (l : r < P.m) (locK : Loc P.S r K) : ∃ Q, Pinned P Q r K := by
  obtain ⟨T,t⟩ := Clone.build (Nat.lt_of_lt_of_le l P.size) locK
  have a : P.m ≤ P.A.n := Nat.le_trans (Nat.le_add_right _ _) P.wideL
  have b : P.m ≤ P.B.n := Nat.le_trans (Nat.le_add_right _ _) P.wideR
  obtain ⟨X,u,h⟩ := t.change l P.size a P.left.same
  obtain ⟨Y,v,g⟩ := t.change l P.size b P.right.same
  have z := t.moved.later l P.size
  have y : (π₁) P.m = (π₁) P.a+1 :=
    (linear_shift _ _).succ (Nat.le_of_lt_succ l)
  have xl := P.left.rebased z (u.moved.later l a) h
  have yr := P.right.rebased z (v.moved.later l b) g
  unfold Scene.m at y
  rw [y] at xl yr
  exact ⟨⟨T,X,Y,(π₁) P.a,xl,yr⟩,l,rfl,t,u,v⟩

theorem Pinned.maps (p : Pinned P Q r K) : Mapped P Q (π₁) := by
  have lin := (linear_shift r 1).sub (Nat.le_of_lt_succ p.early)
  have h : (π₁) P.m = Q.m :=
    (lin.succ (Nat.le_refl _)).trans (congrArg Nat.succ p.anchor)
  refine ⟨p.anchor,lin,?_,?_⟩
  · unfold lhs; rw [← h]
    exact (p.left.moved.later p.early (Nat.le_trans (Nat.le_add_right _ _) P.wideL)).keep_cut d P.wideL
  · unfold rhs; rw [← h]
    exact (p.right.moved.later p.early (Nat.le_trans (Nat.le_add_right _ _) P.wideR)).keep_cut e P.wideR

theorem Pinned.guard (p : Pinned P Q r K) (h : Guard P L c) :
    Guard Q (L.map (π₁)) (ρ₁ c) := by
  have y : Q.m = ρ₁ P.m := p.maps.at_m.symm.trans
    ((push_right (Nat.le_of_lt p.early)).trans (push_right p.early).symm)
  have m := p.common.moved.mono
  refine ⟨(Addr.map_valid m).mpr h.shape,((Addr.strict m) (Addr.lt_sky h.pos)).ne,
    by rw [y];exact (pushMono _ _).monotone h.before,by rw [Addr.q_map h.pos];exact p.common.cut h.common,?_⟩
  intro v
  rw [y] at v
  obtain ⟨l,t⟩ := h.both ((pushMono _ _).lt_iff_lt.mp v)
  rw [Addr.q_map h.pos]
  exact ⟨p.left.cut l,p.right.cut t⟩

theorem Pinned.gap (p : Pinned P Q r K)
    (z : P.lhs K P.a (P.a+n)) :
    Within P.lhs Q.rhs (π₁) P.a n := by
  intro k i l b
  exact p.right.within z l (take_bit.mp b).2

theorem Pinned.along (p : Pinned P Q r K) {k} (t : Used Q k) :
    ∃ u, Used P u ∧ k ≤ u.map (π₁) := by
  obtain ⟨j,b⟩ := t
  rw [← p.anchor] at b
  have l := lt b
  have e := p.maps.linear.back l.le
  rw [← e] at b l
  have r := p.common.moved
  obtain ⟨_,u,a,w⟩ := r.packed.back (r.below (bound b)) (r.mono.lt_iff_lt.mp l)
    (Group.last r.mono _) b
  exact ⟨u,⟨_,a⟩,w⟩

theorem Pinned.robust (p : Pinned P Q r K)
    (z : P.lhs K P.a (P.a+n)) (h : Robust P P.lhs n) : Robust Q Q.lhs n := by
  apply h.transfer p.maps p.along _ (bound z)
  intro L c v t u
  refine ⟨⟨_,p.guard v⟩,p.common.clear ?_⟩
  exact fun _ => lt_of_not_ge (fun w => u (Table.lower z
    ((P.leftS.loc (Nat.lt_succ_self _)).mpr t) w))

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Pinned.robust
