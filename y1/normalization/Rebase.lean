import Embedding
import PeakMap

/-!
# Attaching a suffix after changing a common prefix

The prefix may be widened into groups. There may also be unused columns
between it and the suffix. At and after the first new endpoint the suffix
is consecutive and every incoming bit is determined by the old column.
-/
namespace OneY.Normalization
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Stretch
variable {f g : Stretch} {m i j : Nat}

def Linear (f : Stretch) (m : Nat) : Prop :=
  ∀ ⦃j⦄, m ≤ j → f j = f m + (j-m)

theorem Linear.diff (h : f.Linear m) (a : m ≤ i) (b : i ≤ j) : f j = f i + (j-i) := by
  rw [h (Nat.le_trans a b),h a]; omega

theorem Linear.succ (h : f.Linear m) (a : m ≤ i) : f (i+1) = f i+1 := by
  rw [h (Nat.le_succ_of_le a),h a]; omega

theorem Linear.sub (h : f.Linear m) (a : m ≤ i) : f.Linear i :=
  fun ⦃_⦄ b => h.diff a b

theorem Linear.back (h : f.Linear m) (a : f m ≤ i) :
    f (f.dn i) = i ∧ f.dn i = m+(i-f m) := by
  have e : f (m+(i-f m)) = i := by rw [h (by omega : m ≤ m+(i-f m))]; omega
  have t : f.dn i = m+(i-f m) := (congrArg f.dn e.symm).trans (f.project _)
  exact ⟨by rw [t,e],t⟩

theorem Linear.thin (h : f.Linear m) (a : m < j) : f.Thin j := by
  intro i b
  have e : f (j-1)+1 = f j := by rw [← h.succ (by omega : m ≤ j-1),Nat.sub_add_cancel (by omega)]
  exact Nat.lt_of_le_of_lt (f.adj.mpr (by omega : i ≤ f (j-1))) (by omega)

theorem Linear.comp (h : f.Linear m) (z : g.Linear (f m)) : (g.comp f).Linear m := by
  intro i a
  change g (f i) = g (f m) + (i-m)
  rw [z (f.mono a),h a]; omega

theorem linear_shift (a d : Nat) : (shift a d).Linear a := by
  intro i l
  change push a d i = push a d a+(i-a)
  rw [push_right _ l,push_base]; omega

theorem injective (f : Stretch) {i j} (e : f i = f j) : i = j :=
  Nat.le_antisymm (f.reflects (Nat.le_of_eq e)) (f.reflects (Nat.le_of_eq e.symm))

end Stretch

namespace Table
variable {A B C D X Y : Table} {q k m i j a b n x : Nat} {f g : Stretch}

structure Rebase (A B : Table) (f : Stretch) (m : Nat) : Prop where
  size : m ≤ A.n
  width : B.n = f A.n
  linear : f.Linear m
  packed : Packed A B f A.n
  clean : ∀ {k q i j}, m ≤ j → B k q i (f j) → f.dn i < j

namespace Rebase

theorem before (h : Rebase A B f m) : f m ≤ B.n := h.width.symm ▸ f.mono h.size

theorem inside (h : Rebase A B f m) (l : j < A.n) : f j < B.n :=
  Nat.lt_of_lt_of_eq (f.strict l) h.width.symm

theorem below (h : Rebase A B f m) (l : f j < B.n) : j < A.n :=
  Nat.lt_of_not_ge (fun e => Nat.not_le.mpr l (h.width.symm ▸ f.mono e))

theorem end_eq (h : Rebase A B f m) (l : m ≤ x) (w : A.n = x+1) : B.n = f x+1 :=
  h.width.trans (by rw [w,h.linear.succ l])

theorem rel (h : Rebase A B f m) (u : m ≤ j) :
    B k q i (f j) ↔ Admit B f k q i ∧ A k (f.dn q) (f.dn i) j := by
  constructor
  · intro e
    exact (h.packed (h.below (bound e)) (h.clean u e)).mp e
  · intro e
    exact (h.packed (bound e.2) (lt e.2)).mpr e

theorem early (h : Rebase A B f m) (u : m ≤ j) (a : B k q i (f j)) (l : i < f m) :
    f.dn i < m := by
  have w := ((h.rel u).mp a).1.2
  rcases Nat.eq_or_lt_of_le (f.adj.mpr (Nat.le_of_lt l)) with e|e
  · unfold Stop at w
    rw [e] at w
    exact h.clean (Nat.le_refl _) (w.resolve_left (Nat.ne_of_lt l))
  · exact e

theorem injects (h : Rebase A B f m) : Injects A B f.up :=
  ⟨fun l => h.inside l,fun l _ => f.strict l,
    fun ⦃_ _ _ _⦄ l e => (h.packed.image l).mpr e⟩

theorem comp (h : Rebase A B f m) (t : Rebase B C g (f m)) : Rebase A C (g.comp f) m := by
  refine ⟨h.size,t.width.trans (congrArg g.up h.width), h.linear.comp t.linear,
    Packed.comp h.packed t.packed (fun _ e => h.inside e),?_⟩
  intro k q i j l a
  exact h.clean l ((t.rel (f.mono l)).mp a).2

theorem one (s : m ≤ A.n) : Rebase A A Stretch.one m := by
  refine ⟨s,rfl,?_,Packed.one _ _,fun _ e => lt e⟩
  intro j l
  change j = m+(j-m); omega

theorem trim (h : Rebase A B f m) (l : m ≤ n) (u : n ≤ A.n) :
    Rebase (A.take n) (B.take (f n)) f m := by
  have r := Nat.le_trans (f.mono u) (Nat.le_of_eq h.width.symm)
  have w : (A.take n).n = n := Nat.min_eq_left u
  refine ⟨by rw [w]; exact l,?_,h.linear,?_,fun t a => h.clean t (take_bit.mp a).2⟩
  · rw [w,take_n,Nat.min_eq_left r]
  · rw [w]
    exact ((h.packed.restrict u).congr (take_same _ _).symm).same (take_same _ _).symm
      (fun _ e => f.strict e)

theorem later (h : Rebase A B f m) (l : m ≤ n) (u : n ≤ A.n) : Rebase A B f n :=
  ⟨u,h.width,h.linear.sub l,h.packed,fun t => h.clean (Nat.le_trans l t)⟩


theorem build_aux (w : f m ≤ B.n) (p : Packed A B f m) (h : f.Linear m) (l : m ≤ n) :
    ∃ D : Table, D.n = f n ∧ Same D B (f m) ∧ Packed A D f n ∧
      ∀ {k q i j}, m ≤ j → D k q i (f j) → f.dn i < j := by
  induction l with
  | refl =>
    refine ⟨B.take (f m),Nat.min_eq_left w,take_same _ _,?_,?_⟩
    · exact p.same (take_same _ _).symm (fun _ l => f.strict l)
    · intro k q i j u e
      exact False.elim (Nat.not_le.mpr (take_bit.mp e).1 (f.mono u))
  | @step n l ih =>
    obtain ⟨C,cw,a,t,r⟩ := ih
    refine ⟨t.next,(h.succ l).symm,(t.next_same.restrict (f.mono l)).trans a,t.next_packed,?_⟩
    intro k q i j u e
    rcases Nat.lt_trichotomy j n with z|eq|z
    · exact r u ((t.next_same (f.strict z)).mp e)
    · subst j
      exact lt ((put_last t.fits_widened).mp e).2
    · have w := bound e
      rw [t.next_n] at w
      have := f.strict z; omega

theorem build (w : f m ≤ B.n) (p : Packed A B f m) (h : f.Linear m) (l : m ≤ A.n) :
    ∃ D : Table, Rebase A D f m ∧ Same D B (f m) := by
  obtain ⟨D,u,v,z,c⟩ := build_aux w p h l
  exact ⟨D,⟨l,u,h,z,c⟩,v⟩

theorem same_tail (h : Rebase A B f m) (t : Rebase C D f m)
    (p : Same B D (f m)) (ac : Same A C n) (_l : m ≤ n) :
    Same B D (f n) := by
  intro k q i j y
  rcases Nat.lt_or_ge j (f m) with u|u
  · exact p u
  obtain ⟨a,e⟩ := h.linear.back u
  have r : m ≤ f.dn j := by omega
  have b : f.dn j < n := Nat.lt_of_not_ge (fun v => Nat.not_le.mpr y (a ▸ f.mono v))
  rw [← a,h.rel r,t.rel r,ac b]
  refine and_congr_left fun _ => ?_
  have eq (v : Nat) :
      Stop B f k q v ↔ Stop D f k q v := by
    rcases Nat.lt_or_ge v (f m) with a'|a'
    · rcases Nat.eq_or_lt_of_le (f.adj.mpr (Nat.le_of_lt a')) with g|g
      · unfold Stop
        rw [g]
        have b' : ¬ B k q v (f m) := fun z => Nat.ne_of_lt (h.clean (Nat.le_refl _) z) g
        have d' : ¬ D k q v (f m) := fun z => Nat.ne_of_lt (t.clean (Nat.le_refl _) z) g
        simp only [b',d']
      · simp only [Stop,p (f.strict g)]
    · have g := (h.linear.back a').1.symm
      exact iff_of_true (.inl g) (.inl g)
  exact and_congr (eq q) (eq i)

end Rebase
end Table
end OneY.Normalization
