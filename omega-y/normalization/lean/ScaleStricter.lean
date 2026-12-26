import ScaleLift

/-!
Strict descent survives a common change of background.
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
open OneY.CopyCoordinates
open OneY.Normalization (Matched)
theorem Goes.same (a : Goes X A) (w : A.n = x+1) : Same X A x := by
  cases a with
  | @pop _ v s => rw [show v = x by omega]; exact take_same _ _
  | @copy _ _ v _ _ _ s p b =>
    have e : v = x := by omega
    subst v
    exact ((take_same _ _).restrict (border_ge _ _ _)).trans
      ((b.start.restrict (Nat.le_succ _)).trans p.down_same)

theorem Goes.minimal (h : Goes X A) : A.n ≤ X.n+1 := by
  cases h with
  | pop w =>
    rw [take_n]
    omega
  | @copy _ _ x _ y n w p t l =>
    rw [take_n,Nat.min_eq_left l]
    have := border_ge x y n
    omega

theorem Goes.start (a : Goes X A) (l : m < A.n) : m ≤ X.n ∧ Same X A m := by
  obtain ⟨v,w⟩ := step_width a
  have := a.minimal
  exact ⟨by omega,(a.same w).restrict (by omega)⟩

namespace Rebase
theorem peak (h : Rebase A B f m) (a : m ≤ x) (p : Peak A x P y) :
    Peak B (f x) (P.map f) (f y) := by
  refine ⟨h.injects.apply p.bit,?_⟩
  intro g t v
  obtain ⟨i,l,o⟩ := h.clean a v
  obtain ⟨_,k,u,z⟩ := (h.rel a o).mp v
  have d := Addr.strict h.mono
  refine ⟨z.trans (d.monotone (p.high u).1),?_⟩
  intro w
  have kh := le_antisymm (p.high u).1 (d.le_iff_le.mp (w.symm.trans_le z))
  exact o.cap.trans (h.mono.monotone ((p.high u).2 kh))

theorem blank (h : Rebase A B f m) (a : m ≤ x) (p : Blank A x) : Blank B (f x) := by
  intro g t v
  obtain ⟨i,l,o⟩ := h.clean a v
  obtain ⟨_,k,u,z⟩ := (h.rel a o).mp v
  exact p u

theorem sync (h : Rebase A B f m) (l : m < A.n) (a : Goes X A) :
    ∃ Y F, Goes Y B ∧ Injects X Y F ∧
      (∀ i, i < m → f i = F i) ∧ (∀ j, m ≤ j → j < X.n → f m ≤ F j) := by
  cases a with
  | @pop _ x w b =>
    have mx : m ≤ x := by omega
    have r := h.end_eq mx w
    have z := h.blank mx b
    refine ⟨_,f,.pop r z,h.injects.cut (by omega) (by omega)
      (fun _ e => h.mono e),fun _ _ => rfl,fun _ e _ => h.mono.monotone e⟩
  | @copy _ W x K y n w p t wide =>
    have mx : m ≤ x := by omega
    have r := h.end_eq mx w
    have p' := h.peak mx p
    let C : Context := ⟨y,x,p.left⟩
    let D : Context := ⟨f y,f x,p'.left⟩
    have ma : Matched C D f := ⟨rfl,rfl,fun e _ => h.mono e⟩
    obtain ⟨Y,b,u⟩ := p'.build n
    have sy : D.width n ≤ Y.n := Nat.le_of_lt (by
      change border (f x) (f y) n < Y.n; omega)
    have carries := bands ma (h.injects.both_down p p' rfl).maps t b
    refine ⟨Y.take (D.width n),Matched.image C D f,.copy r p' b sy,⟨?_,?_,?_⟩,?_,?_⟩
    · intro i e
      rw [take_n,Nat.min_eq_left wide] at e
      rw [take_n,Nat.min_eq_left sy]
      exact ma.bound e
    · exact fun e _ => ma.strict e
    · intro k i j _ a
      obtain ⟨lj,pj⟩ := take_bit.mp a
      exact take_bit.mpr ⟨ma.bound lj,carries (Nat.lt_succ_of_lt lj) pj⟩
    · exact fun _ e => (ma.original (Nat.le_trans (Nat.le_of_lt e) mx)).symm
    · intro j mj _
      rw [← ma.original mx]
      rcases Nat.eq_or_lt_of_le mj with e|e
      · rw [e]
      · exact Nat.le_of_lt (ma.strict e)

theorem covers (h : Rebase A B f m) (l : m < A.n) (a : Goes X A)
    (c : Rebase X Y f m) (s : Same Y B (f m)) :
    ∃ D, Goes D B ∧ Into Y D := by
  obtain ⟨D,F,t,p,u,v⟩ := h.sync l a
  have z := t.start (h.inside l)
  exact ⟨D,t,_,c.lift_embedding p u v z.1 (s.trans z.2.symm)⟩

end Rebase

theorem Same.le (s : Same X A m) (x : m ≤ X.n) (a : A.n = m) : A.rho ≤ X.rho := by
  rw [← take_eq s x a]; exact take_le _ _

namespace Rebase

theorem orig (h : Rebase A B f m) (c : Rebase X Y f m)
    (s : Same Y B (f m)) : Same X A m := by
  exact (c.packed.restrict c.size).same_of (h.packed.restrict h.size) s
    (fun _ l => h.mono l)

theorem change (h : Rebase A B f m) (u : m ≤ X.n) (e : Same X A m) :
    ∃ Y, Rebase X Y f m ∧ Same Y B (f m) :=
  build h.before ((h.packed.restrict h.size).source e) h.linear u

theorem strict_step (h : Rebase A B f m) (a : Goes X A)
    (c : Rebase X Y f m) (s : Same Y B (f m)) : Y.rho < B.rho := by
  rcases Nat.eq_or_lt_of_le h.size with w|l
  · exact False.elim (not_le.mpr (step_lt a) ((h.orig c s).le c.size w.symm))
  obtain ⟨D,b,u⟩ := h.covers l a c s
  exact lt_of_le_of_lt u.le (step_lt b)

theorem strict (h : Rebase A B f m) (a : Desc X A)
    (c : Rebase X Y f m) (s : Same Y B (f m)) : Y.rho < B.rho := by
  induction a generalizing B with
  | single e => exact h.strict_step e c s
  | @tail U A t e ih =>
    have l : m < A.n := by
      rcases Nat.eq_or_lt_of_le h.size with w|l
      · exact False.elim (not_le.mpr (desc_lt (.tail t e)) ((h.orig c s).le c.size w.symm))
      · exact l
    obtain ⟨u,r⟩ := e.start l
    obtain ⟨D,g,v⟩ := h.change u r
    exact lt_trans (ih g (s.trans v.symm)) (h.strict_step e g v)

end Rebase

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Rebase.strict
