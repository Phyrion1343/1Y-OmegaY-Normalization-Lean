import ScaleFactor

/-!
A shortest first failure always has a controller. Its root is the last return at that column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
theorem Peak.max_return (p : Peak G x P y) (o : Ordered G)
    (l : j < x) (v : Match p.down j p.down x j) : j ≤ y := by
  apply Nat.le_of_not_lt
  intro b
  have no : ¬ G P y j := fun z =>
    ((p.right_iff le_rfl).mp ((v b).mp ((p.down_same l).mpr z))).2.ne rfl
  obtain ⟨m,k,t,u,a,c⟩ := o l b p.bit no
  exact c ((p.far_iff t).mp ((v u).mp ((p.down_same l).mpr a)))

structure Shortest (A : Table) (a m t : Nat) : Prop where
  bad : Excess A a m t
  prior : Prior A t
  least : ∀ ⦃r b⦄, Excess A r b t → m-a ≤ b-r

theorem not_regular (h : ¬Regular A) : ∃ a m t, Shortest A a m t := by
  classical
  have v : ∃ t, ∃ a m, Excess A a m t := by
    apply Classical.byContradiction
    intro b
    exact h fun ⦃r d j⦄ s => b ⟨j+d,r,r+d,d,j,rfl,rfl,s⟩
  let t := Nat.find v
  have pre : Prior A t := by
    intro r d j z
    have w := z.bound_end
    rw [take_n] at w
    have x := z.change ((take_same A t).symm.restrict (by omega))
    have l : t ≤ j+d := Nat.find_min' v ⟨r,r+d,d,j,rfl,rfl,x⟩
    omega
  have w : ∃ u, ∃ a m, Excess A a m t ∧ m-a = u := by
    obtain ⟨a,m,e⟩ := Nat.find_spec v
    exact ⟨m-a,a,m,e,rfl⟩
  obtain ⟨a,m,h,e⟩ := Nat.find_spec w
  exact ⟨a,m,t,h,pre,fun ⦃r b⦄ y => e.symm ▸ Nat.find_min' w ⟨r,b,y,rfl⟩⟩

theorem Excess.left (h : Excess A a m t) : a < m :=
  Nat.lt_of_sub_pos h.period.width

theorem Excess.match_at (h : Excess A a m t) : Match A a A m a := by
  obtain ⟨d,j,rfl,rfl,z⟩ := h
  exact fun ⦃_ _⦄ l => (z.prior.late z.start le_rfl l).symm

theorem Rise.anchor (h : Rise A G m P a) : Match A a A m a := by
  have l := h.peak.left
  intro u i w
  exact (h.pre l).symm.trans ((h.peak.left_iff w).symm.trans
    (h.same (Nat.lt_succ_self _)))

theorem Rise.begin (h : Rise A G m P a) : Slide A A a (m-a) (a+1) := by
  have s : Anchor A A a (m-a) := by
    have l := h.peak.left
    refine ⟨.refl _ _,by rw [Nat.add_sub_of_le l.le];exact h.anchor,?_⟩
    intro i u v
    have w : A.BelowCol i m := by rwa [Nat.add_sub_of_le l.le] at v
    have t := w.left
    rcases u.eq_or_lt with rfl|s
    · exact ⟨rfl,.inl rfl⟩
    have y : h.peak.down.BelowCol i m := by
      obtain ⟨k,e⟩ := w
      exact ⟨_,(h.same (Nat.lt_succ_self _)).mpr e⟩
    obtain ⟨k,e⟩ := h.peak.hook u y
    exact ⟨rfl,.inr (.inr (BelowCol.chain ⟨k,(h.same (Nat.lt_succ_self _)).mp e⟩ w s))⟩
  exact s.start

namespace Shortest

theorem no_factor (h : Shortest A a m t) (l : a ≤ r) (p : 0 < d) (w : r+d ≤ m)
    (s : Slide A A r d (m-d+1)) : m-a ≤ d := by
  apply Nat.le_of_not_lt
  intro b
  have z := h.bad.start
  have v := h.bad.period
  let e := m-a-d
  let j := t-(m-a)
  have e' : e+d = m-a := by unfold e;omega
  have t' : j+(e+d) = t := by unfold j;omega
  have v' : Over A a (e+d) j := by rw [e'];exact v
  have u := v'.factor (by rw [t'];exact h.prior) l (by omega) (by omega) p (by
    rw [show a+e+1 = m-d+1 by omega];exact s)
  have := h.least (show Excess A r (r+d) t from ⟨d,j+e,rfl,by omega,u⟩)
  omega

theorem controller (h : Shortest A a m t) (o : Ordered A) :
    ∃ G P, Rise A G m P a := by
  have v := h.bad.left
  have z := h.bad.start
  have u := h.bad.bound_end
  obtain ⟨G,P,r,b⟩ := o.rise (by omega : 0 < m) (by omega)
  have w : a ≤ r := by
    apply b.peak.max_return b.ordered v
    intro K i l
    exact (b.same (Nat.lt_succ_of_lt v)).trans ((h.bad.match_at l).trans
      (b.same (Nat.lt_succ_self _)).symm)
  have e := b.peak.left
  have g := h.no_factor w (Nat.sub_pos_of_lt e) (by omega)
    (by rw [show m-(m-r)+1 = r+1 by omega];exact b.begin)
  rw [show a = r by omega]
  exact ⟨G,P,b⟩

end Shortest

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Shortest.controller
