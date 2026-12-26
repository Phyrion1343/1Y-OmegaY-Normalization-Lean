import ScaleRuns

/-!
A first failure with a disconnected seam is removed by deleting all independent copies at once.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
structure Change (A W : Table) (x : Nat) : Prop where
  valid : Ordered W
  old : Same W A x
  advance : Short A x W x x
  rank : W.rho = A.rho

theorem Peak.carries (p : Peak F x K y) (w : Same F G x)
    (h : Short G x F x x) (o : Ordered G) (g : Touch G a x) : Touch p.down a x := by
  have v : AtMost G p.down x := p.no_between w.symm o h
  obtain ⟨i,z,t⟩ := AtMost.promote v (w.symm.trans p.down_same.symm) g
  rcases Nat.eq_or_lt_of_le z with e|e
  · rwa [e]
  exact ((o.interval g e (Nat.le_of_lt t.lt)).change (p.down_same.trans w) t.lt).trans t

theorem Desc.short (h : Desc G F) (s : Same F G x) (_o : Ordered G) (t : Ordered F)
    (w : G.n = x+1) (l : F.n = x+1) : Short G x F x x := by
  rcases s.tri with e|e|e
  · exact ((desc_lt h).asymm (desc_lt (desc_last t l s e w))).elim
  · exact ((desc_lt h).ne (congrArg rho (s.forced l w e).symm)).elim
  exact e

theorem Free.restrict (h : Free A a d) (m : Nat) : Free (A.take m) a d :=
  fun ⦃_ _ _⦄ l b w t => h l b w (take_bit.mp t).2

namespace Mismatch
variable {p : Peak G m K a}
local notation "L" => ((n+1)*(m-a))

theorem free (h : Mismatch p X Z x n) (z : ¬ Touch p.down a m)
    (o : Ordered A) (s : Same A X (x+L+1)) (l : j ≤ n+1) :
    Free A a (j*(m-a)) := by
  intro k i t e b w g
  cases j with
  | zero => simp at b;omega
  | succ j =>
    have eq := border_succ p.left j
    have e' := h.border_eq
    have prior : Same Z A (x+L) := h.prior.trans (s.symm.restrict (Nat.le_succ _))
    have bv : a+(j+1)*(m-a) < x+L := by
      have := border_mono m a (by omega : j ≤ n)
      have := h.first
      omega
    obtain ⟨_,u⟩ := (o.interval (touch g) b w).change prior bv
    obtain ⟨_,v,_⟩ := h.tiles.filled (by omega : j ≤ n+1) eq.symm e u
    rw [← eq] at v
    exact z (touch ((h.tiles.seam p (by omega) (Nat.le_refl _)).mp v))

theorem remove (h : Mismatch p X Z x n) (w : x+L < A.n)
    (s : Same A X (x+L+1)) (t : Ins S A a L) :
    Same S A x ∧ Short A x S x x := by
  have r : x+1 ≤ S.n := by rw [t.width] at w;omega
  obtain ⟨v,e⟩ := Slide.reflect_lt h.repeated (t.slide.restrict r) h.first
    (h.prior.trans (s.symm.restrict (Nat.le_succ _))) (Short.change_right h.lost s)
  exact ⟨v.symm.trans (s.symm.restrict (by omega)),
    (s.symm.restrict (by omega : x+1 ≤ x+L+1)).short e⟩

theorem self_run (h : Mismatch p X Z x n) (z : ¬ Touch p.down a m)
    (o : Ordered A) (s : Same A X (x+L+1)) (t : Ins S A a L) (w : x < S.n)
    (e : G = S.take (x+1)) : A.rho = S.rho := by
  have v := h.origin
  have l := h.first
  have eq : m = x := by rw [e,take_n] at v;omega
  subst x
  have av := p.left
  apply t.guard (by omega : a ≤ m+1) w
  have ins := t.trim (by omega : a ≤ m+1) w
  rw [← e] at ins ⊢
  have d : a+(m-a) = m := by omega
  have c : Peak G (a+(m-a)) K a := by rwa [d]
  refine ins.many c (by rw [d];exact v) ?_ ?_
  · intro b g
    rw [d]
    have j := (h.tiles.block b (by omega)).restrict (Nat.le_succ _)
    apply (j.source p.down_same.symm).target (h.prior.trans ((s.symm.restrict
      (Nat.le_succ _)).trans ((take_same A _).symm.restrict (by omega))))
    intro i u
    have := border_strict av g
    unfold border at this
    unfold push;split <;> omega
  · exact fun _ g => (h.free z o s (Nat.le_of_lt g)).restrict _

theorem start_desc (h : Mismatch p X Z x n) (w : x+L < A.n)
    (s : Same A X (x+L+1)) : Desc (A.take (a+L)) G := by
  have v := h.first
  have r := h.border_eq
  have t := h.long
  have u := (s.restrict (Nat.le_succ _)).trans h.prior.symm
  rw [(u.restrict (Nat.add_le_add_right (Nat.le_of_lt v) _)).cuts (by omega) (by omega),r]
  exact .single (.copy h.origin p (h.tiles.lower _ (Nat.le_succ _)) (by omega))

theorem other_run (h : Mismatch p X Z x n) (w : x+L < A.n)
    (s : Same A X (x+L+1)) (t : Ins S A a L) (b : x < S.n)
    (og : Ordered G) (f : Ordered (S.take (x+1))) (j : Desc G (S.take (x+1)))
    (v : Same (S.take (x+1)) X x) (r' : Short X x (S.take (x+1)) x x) :
    A.rho = S.rho := by
  rcases split_last (S.take (x+1)) x with q|⟨_,_,u⟩
  · obtain ⟨_,_,_,c,_⟩ := r'.witness
    exact False.elim (q c)
  refine sibling t b u (.inl ⟨Relation.TransGen.trans (h.start_desc w s) j,?_⟩)
  rcases Nat.eq_or_lt_of_le h.last with eq|lt'
  · subst m
    have eq' := v.trans h.same
    exact u.carries eq' (j.short eq' og f h.origin (Nat.min_eq_left b)) og (touch p.bit)
  exact u.carries v r' h.ordered
    ((og.interval (touch p.bit) h.first h.last).change h.same lt')

theorem independent_change (h : Mismatch p X Z x n) (z : ¬ Touch p.down a m)
    (o : Ordered A) (s : A.take (x+L+1) = X) (og : Ordered G) (u : Local X G x) :
    ∃ S, Ins S A a L ∧ Change A S x := by
  have v := h.first
  have w : x+L < A.n := by have := h.width;rw [← s,take_n] at this;omega
  have old : Same A X (x+L+1) := by rw [← s];exact (take_same _ _).symm
  obtain ⟨S,t⟩ := (h.free z o old (Nat.le_refl _)).omit (by omega)
  have b : x < S.n := by rw [t.width] at w;omega
  obtain ⟨l,c⟩ := h.remove w old t
  have o' := t.ordered o
  refine ⟨S,t,o',l,c,Eq.symm ?_⟩
  have same := (((take_same S (x+1)).restrict (Nat.le_succ _)).trans l).trans
    (old.restrict (by omega : x ≤ x+L+1))
  have adv : Short X x (S.take (x+1)) x x := by
    exact Short.change_right ((old.restrict (by omega : x+1 ≤ x+L+1)).short c)
      (take_same _ _)
  rcases u.reach same adv (o'.take _) (Nat.min_eq_left b) with e|e
  · exact h.self_run z o old t b e
  exact h.other_run w old t b og (o'.take _) e same adv

end Mismatch

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Mismatch.independent_change
