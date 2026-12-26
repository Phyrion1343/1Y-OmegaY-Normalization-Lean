import Saturated
import Window
import Pin

/-! # The active row bound at every new anchor -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {Y : Table} {f : Stretch} {d e n k q : Nat}

namespace Scene

variable {P Q : Scene d e}

/-- To preserve the bound on the enlarged group only the references
at the common anchor, and the exceptional row if any, are needed. -/
structure Respects (P Q : Scene d e) (f : Stretch) (n : Nat) : Prop where
  anchor : f P.a = Q.a
  base : Packed P.S Q.S f P.m
  used : ∀ {k q}, Used Q k q → Used P k (f.dn q)
  ref : ∀ {k q}, Used Q k q → P.lhs k (f.dn q) P.a (P.a+n) → Q.lhs k q Q.a (Q.a+n)
  protect : ∀ {L s c}, Guard P s L c → ¬ P.lhs L s P.a (P.a+n) →
    ∃ b, Guard Q (f s) L b ∧ Clear Q.S f L s

theorem Used.stop (h : Used Q k q) (z : f P.a = Q.a)
    (b : Packed P.S Q.S f P.m) : Stop Q.S f k q q := by
  obtain ⟨j,e⟩ := h
  rcases Nat.eq_or_lt_of_le (le e) with u|u
  · rw [u,← z]
    exact stop_right _ _ _ _ _
  have h' := source e u
  rw [← z] at h'
  exact b.root_stop h' (Nat.lt_succ_self _)

theorem Used.move (h : Used Q k q) (z : f P.a = Q.a) (lin : f.Linear P.a)
    (b : Packed P.S Q.S f P.m) (t : Rebase P.lhs Y f P.m)
    (s : Same Q.lhs Y (Q.a+n+1)) (np : 0 < n)
    (a : P.lhs k (f.dn q) P.a (P.a+n)) : Q.lhs k q Q.a (Q.a+n) := by
  have g := h.stop z b
  have r : f (f.dn q) ≤ Q.a := z ▸ f.mono (f.adj.mpr
    (by rw [z]; obtain ⟨_,e⟩ := h;exact le e : q ≤ f P.a))
  have v : Stop Y f k q q := by
    rcases g with w|w
    · exact .inl w
    exact .inr ((s (by omega : f (f.dn q) < Q.a+n+1)).mp
      ((Q.leftS (Nat.lt_succ_of_le r)).mpr w))
  apply (s (Nat.lt_succ_self _)).mpr
  rw [← z,← add_on lin (Nat.le_refl _) n]
  apply (t.rel (by unfold m;omega : P.m ≤ P.a+n)).mpr
  exact ⟨⟨v,stop_right _ _ _ _ _⟩,by rw [f.project];exact a⟩

theorem Supports.transfer (h : Supports P P.lhs n) (t : Respects P Q f n) :
    Supports Q Q.lhs n := by
  rcases h with h|⟨L,s,c,u,a,mx⟩
  · exact .inl (fun e => t.ref e (h (t.used e)))
  by_cases b : P.lhs L s P.a (P.a+n)
  · left
    intro k q e
    apply t.ref e
    rcases a (t.used e) with v|⟨w,z⟩
    · exact v
    · rwa [w,z]
  obtain ⟨c',g,w⟩ := t.protect u b
  refine .inr ⟨L,f s,c',g,?_,?_⟩
  · intro k q e
    rcases a (t.used e) with v|⟨eq,z⟩
    · exact .inl (t.ref e v)
    subst k
    have hq : q ≤ f s := f.adj.mp (Nat.le_of_eq z)
    rcases Nat.eq_or_lt_of_le hq with y|y
    · exact .inr ⟨rfl,y⟩
    exact False.elim (Nat.ne_of_lt y (w z (e.stop t.anchor t.base)))
  · rintro ⟨J,r,v,l⟩
    exact mx ⟨J,f.dn r,t.used v,l.imp (fun z => z) (fun e => ⟨e.1,f.follows e.2⟩)⟩

theorem Walk.respects (w : Walk P Q f) (np : 0 < n) : Respects P Q f n := by
  have t := w.maps
  refine ⟨t.at_a,t.base,w.tracks.along,fun e =>
    e.move t.at_a t.linear t.base t.left (Same.refl _ _) np,?_⟩
  intro L s c u _
  obtain ⟨⟨_,v⟩,b⟩ := u.walk w
  exact ⟨_,v,b⟩

end Scene

end OneY.Normalization.Table
