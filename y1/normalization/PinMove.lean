import Sustain

/-! # Changing both sides of a comparison at a specified row -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S T X : Table} {r K a d e L s c m n : Nat}

local notation "F" => Stretch.shift r 1

theorem Pin.change (h : Pin S T r K) (l : r < m) (_a : m ≤ S.n)
    (b : m ≤ A.n) (s : Same A S m) :
    ∃ B, Pin A B r K ∧ Same B T ((F).up m) := by
  obtain ⟨B,j,z⟩ := h.moved.change (Nat.le_trans l b) (s.restrict l)
  have m' : (F).up (r+1) = r+1+1 := push_right _ (Nat.le_succ _)
  have u := j.same_tail h.moved z s l
  rw [m'] at z
  have w := Nat.lt_succ_self (r+1)
  exact ⟨B,⟨j,(z.restrict (Nat.le_succ _)).trans (h.same.trans (s.symm.restrict l)),
    (z w).mpr h.link,fun e => h.cap ((z w).mp e)⟩,u⟩

theorem Pin.within (h : Pin A B r K) (z : X K r a (a+d)) (s : Same X A (a+1)) :
    Within X B (F) a d := by
  intro k q i t g v
  obtain ⟨e,w⟩ := Pin.gap t g
  rw [e] at v s z ⊢
  subst i
  rw [show (F).up r = r+1 from push_base _ _] at v
  have l := le v
  have u := h.cap v
  change X k (pull r 1 q) r (r+d)
  rw [pull_left _ l]
  exact lift_lower v z (h.same.trans s.symm) (by omega)

theorem Pin.clear (h : Pin A B r K) (t : r = s → K < L) : Clear B (F) L s := by
  intro i j a
  unfold Stop at a
  rw [j] at a
  rcases a with a|a
  · exact a
  obtain ⟨e,w⟩ := Pin.gap j (lt a)
  rw [e,w,show (F).up r = r+1 from push_base _ _] at a
  exact False.elim (Nat.not_le.mpr (t e.symm) (h.cap a))

namespace Scene
variable {P Q : Scene d e}

structure Pinned (P Q : Scene d e) (r K : Nat) : Prop where
  early : r < P.m
  anchor : (Stretch.shift r 1).up P.a = Q.a
  common : Pin P.S Q.S r K
  left : Pin P.A Q.A r K
  right : Pin P.B Q.B r K

theorem pin_exists (l : r < P.m) (K : Nat) : ∃ Q, Pinned P Q r K := by
  obtain ⟨T,t⟩ := Pin.exists_of_lt (Nat.lt_of_lt_of_le l P.size) K
  have a : P.m ≤ P.A.n := Nat.le_trans (Nat.le_add_right _ _) P.wideL
  have b : P.m ≤ P.B.n := Nat.le_trans (Nat.le_add_right _ _) P.wideR
  obtain ⟨X,u,h⟩ := t.change l P.size a P.left.same
  obtain ⟨Y,v,g⟩ := t.change l P.size b P.right.same
  have z := t.tail l P.size
  have y : (F).up P.m = (F).up P.a+1 :=
    (Stretch.linear_shift _ _).succ (Nat.le_of_lt_succ l)
  have xl := P.left.rebased z (u.tail l a) h
  have yr := P.right.rebased z (v.tail l b) g
  unfold Scene.m at y
  rw [y] at xl yr
  exact ⟨⟨T,X,Y,(F).up P.a,xl,yr⟩,l,rfl,t,u,v⟩

theorem Pinned.maps (p : Pinned P Q r K) : Mapped P Q (F) := by
  have lin := (Stretch.linear_shift r 1).sub (Nat.le_of_lt_succ p.early)
  have h : (F).up P.m = Q.m :=
    (lin.succ (Nat.le_refl _)).trans (congrArg Nat.succ p.anchor)
  refine ⟨p.anchor,lin,?_,?_⟩
  · unfold lhs; rw [← h]
    exact (p.left.tail p.early (Nat.le_trans (Nat.le_add_right _ _) P.wideL)).keep_cut d P.wideL
  · unfold rhs; rw [← h]
    exact (p.right.tail p.early (Nat.le_trans (Nat.le_add_right _ _) P.wideR)).keep_cut e P.wideR

theorem Pinned.guard (p : Pinned P Q r K) (h : Guard P s L c) :
    Guard Q ((F).up s) L (push (r+1) 1 c) := by
  have y : Q.m = push (r+1) 1 P.m := p.maps.at_m.symm.trans
    ((push_right _ (Nat.le_of_lt p.early)).trans (push_right _ p.early).symm)
  refine ⟨by rw [y];exact push_mono _ _ h.before,p.common.limit h.common,?_⟩
  intro v
  rw [y] at v
  obtain ⟨l,t⟩ := h.both (Nat.lt_of_not_ge
    (fun x => Nat.not_le.mpr v (push_mono _ _ x)))
  exact ⟨p.left.limit l,p.right.limit t⟩

theorem Pinned.gap (p : Pinned P Q r K)
    (z : P.lhs K r P.a (P.a+n)) :
    Within P.lhs Q.rhs (F) P.a n := by
  intro k q i l u b
  have t := p.right.within z (P.leftS.trans P.right.same.symm)
  apply t l u
  exact (take_bit.mp b).2

theorem Pinned.respects (p : Pinned P Q r K)
    (z : P.lhs K r P.a (P.a+n)) : Respects P Q (F) n := by
  have a := p.maps
  have t := lt z
  refine ⟨a.at_a,a.base,?_,fun e => e.move a.at_a a.linear a.base a.left
    (Same.refl _ _) (by omega),?_⟩
  · rintro k q ⟨j,b⟩
    rw [← a.at_a] at b
    exact p.common.along b (Nat.le_of_lt_succ p.early)
  · intro L s c v u
    refine ⟨_,p.guard v,p.common.clear ?_⟩
    intro h
    subst s
    rcases Nat.lt_trichotomy K L with w|w|w
    · exact w
    · exact False.elim (u (by rwa [← w]))
    have b := layer z w
    apply False.elim
    apply u
    rcases Nat.eq_or_lt_of_le (le z) with s|s
    · rw [s];exact b
    · have e : P.lhs L r r P.a := by
        have rr : P.lhs K r r P.a := source z s
        exact layer rr w
      exact refine b e

end Scene

end OneY.Normalization.Table
