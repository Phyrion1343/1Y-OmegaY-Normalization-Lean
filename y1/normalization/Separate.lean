import FreeRun

/-! # The minimum-height case of the numerical rewrite -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F G X Y Z D : Table} {K r m a x n k q i j f y d : Nat}

theorem Peak.carries (p : Peak F x K r y) (w : Same F G x)
    (h : Short G x F x x) (o : Ordered G) (g : Touch G a x) : Touch p.down a x := by
  have v : AtMost G p.down x := p.floor w.symm h o
  obtain ⟨i,z,t⟩ := v.promote (w.symm.trans p.down_same.symm) g
  rcases Nat.eq_or_lt_of_le z with e|e
  · rwa [e]
  exact ((o.interval g e (Nat.le_of_lt t.lt)).change (p.down_same.trans w) t.lt).trans t

theorem Desc.short (h : Desc G F) (s : Same F G x) (o : Ordered G) (t : Ordered F)
    (w : G.n = x+1) (l : F.n = x+1) : Short G x F x x := by
  rcases compare_cols F x G x x with e|e|e
  · have := desc_lt h
    rw [e.eq s l w] at this
    exact False.elim (lt_irrefl _ this)
  · exact False.elim (not_le_of_gt (desc_lt h) (le_of_lt (desc_lt (e.desc s t o l w))))
  exact e

theorem Free.restrict (h : Free A a d) (m : Nat) : Free (A.take m) a d :=
  fun ⦃_ _ _ _⦄ l b w t => h l b w t.2

namespace Mismatch
variable {p : Peak G m K r a}
local notation "L" => ((n+1)*(m-a))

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
  have c : Peak G (a+(m-a)) K r a := by rwa [d]
  refine ins.many c (by rw [d];exact v) ?_ ?_
  · intro b g
    rw [d]
    have j := (h.tiles.block b (by omega)).restrict (Nat.le_succ _)
    apply (j.congr p.down_same).same (h.prior.trans ((s.symm.restrict
      (Nat.le_succ _)).trans ((take_same A _).symm.restrict (by omega))))
    intro i u
    change push a _ _ < _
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
  exact .single (.copy h.origin p (h.tiles.restrict (Nat.le_succ _)) (by omega))

theorem other_run (h : Mismatch p X Z x n) (w : x+L < A.n)
    (s : Same A X (x+L+1)) (t : Ins S A a L) (b : x < S.n)
    (og : Ordered G) (f : Ordered (S.take (x+1))) (j : Desc G (S.take (x+1)))
    (v : Same (S.take (x+1)) X x) (r' : Short X x (S.take (x+1)) x x) :
    A.rho = S.rho := by
  rcases split_last (S.take (x+1)) x with q|⟨_,_,_,u⟩
  · obtain ⟨_,_,_,_,c,_⟩ := r'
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
    obtain ⟨i,k,q,e,y,n',g⟩ := (old.restrict (by omega : x+1 ≤ x+L+1)).short c
    exact ⟨_,_,_,e,⟨Nat.lt_succ_self _,y⟩,n',
      fun ⦃_ _ _⦄ r' j' => (g r' j').trans (take_same _ _ (Nat.lt_succ_self _)).symm⟩
  rcases u.reach same adv (o'.trim _) (Nat.min_eq_left b) with e|e
  · exact h.self_run z o old t b e
  exact h.other_run w old t b og (o'.trim _) e same adv

end Mismatch

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Mismatch.independent_change
