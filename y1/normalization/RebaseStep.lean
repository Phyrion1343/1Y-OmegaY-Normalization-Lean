import LiftEmbedding
import Simulation

/-!
# An actual step after a background change covers the changed child

The two diagrams need not be exactly equal after such a change:
at the seam new rows can intervene between the old height and its
predecessor. A rank inequality is obtained from a concrete embedding.
-/
namespace OneY.Normalization.Table
open CopyCoordinates
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A B C D X Y : Table} {m n x y K g i j k q : Nat} {f : Stretch}

theorem Goes.same (a : Goes X A) (w : A.n = x+1) : Same X A x := by
  cases a with
  | @pop _ v s => rw [show v = x by omega]; exact take_same _ _
  | @copy _ _ v _ _ _ _ s p b =>
    have e : v = x := by omega
    subst v
    exact ((take_same _ _).restrict (border_ge _ _ _)).trans
      ((b.start.restrict (Nat.le_succ _)).trans p.down_same)

theorem Goes.minimal (h : Goes X A) : A.n ≤ X.n+1 := by
  cases h with
  | pop w =>
    rw [take_n]
    omega
  | @copy _ _ x _ _ y n w p t l =>
    rw [take_n,Nat.min_eq_left l]
    have := border_ge x y n
    omega

theorem Goes.start (a : Goes X A) (l : m < A.n) : m ≤ X.n ∧ Same X A m := by
  obtain ⟨v,w⟩ := step_width a
  have := a.minimal
  exact ⟨by omega,(a.same w).restrict (by omega)⟩

namespace Rebase

theorem peak (h : Rebase A B f m) (a : m ≤ x) (p : Peak A x K g y) :
    Peak B (f x) K (f g) (f y) := by
  refine ⟨h.injects.apply p.bit,?_⟩
  intro k q i e
  obtain ⟨l,u,s⟩ := p.high ((h.rel a).mp e).2
  refine ⟨l,fun t => f.adj.mp (u t),?_⟩
  intro t b; subst q
  exact f.adj.mp (s t (f.project _))

theorem sync (h : Rebase A B f m) (l : m < A.n) (a : Goes X A) :
    ∃ Y F, Goes Y B ∧ Injects X Y F ∧
      (∀ i, i < m → f i = F i) ∧ (∀ j, m ≤ j → j < X.n → f m ≤ F j) := by
  cases a with
  | @pop _ x w b =>
    have mx : m ≤ x := by omega
    have r := h.end_eq mx w
    have z : Blank B (f x) := fun ⦃_ _ _⦄ e => b ((h.rel mx).mp e).2
    refine ⟨_,f.up,.pop r z,h.injects.cut (by omega) (by omega)
      (fun _ e => f.strict e),fun _ _ => rfl,fun _ e _ => f.mono e⟩
  | @copy _ W x K g y n w p t wide =>
    have mx : m ≤ x := by omega
    have r := h.end_eq mx w
    have p' := h.peak mx p
    let C : Context := ⟨y,x,p.left⟩
    let D : Context := ⟨f y,f x,p'.left⟩
    have ma : Matched C D f.up := ⟨rfl,rfl,fun e _ => f.strict e⟩
    obtain ⟨Y,b,u⟩ := p'.build n
    have sy : D.width n ≤ Y.n := Nat.le_of_lt (by
      change border (f x) (f y) n < Y.n; omega)
    have carries := ma.all_bands (h.injects.both_down p p' rfl).maps t b
    refine ⟨Y.take (D.width n),Matched.image C D f.up,.copy r p' b sy,⟨?_,?_,?_⟩,?_,?_⟩
    · intro i e
      rw [take_n,Nat.min_eq_left wide] at e
      rw [take_n,Nat.min_eq_left sy]
      exact ma.bound e
    · exact fun e _ => ma.strict e
    · intro k q i j _ a
      obtain ⟨lj,pj⟩ := take_bit.mp a
      exact take_bit.mpr ⟨ma.bound lj,carries (Nat.lt_succ_of_lt lj) pj⟩
    · exact fun _ e => (ma.original (Nat.le_trans (Nat.le_of_lt e) mx)).symm
    · intro j mj _
      rw [← ma.original mx]
      rcases Nat.eq_or_lt_of_le mj with e|e
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (ma.strict e)

theorem covers (h : Rebase A B f m) (l : m < A.n) (a : Goes X A)
    (c : Rebase X Y f m) (s : Same Y B (f m)) :
    ∃ D, Goes D B ∧ Into Y D := by
  obtain ⟨D,F,t,p,u,v⟩ := h.sync l a
  have z := t.start (h.inside l)
  exact ⟨D,t,_,c.lift_embedding p u v z.1 (s.trans z.2.symm)⟩

end Rebase
end OneY.Normalization.Table
