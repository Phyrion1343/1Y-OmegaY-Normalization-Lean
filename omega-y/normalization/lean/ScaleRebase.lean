import ScaleLine

/-!
Changing a common prefix and reattaching the remaining columns.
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
structure Rebase (A B : Table) (f : ℕ → ℕ) (m : Nat) : Prop where
  size : m ≤ A.n
  width : B.n = f A.n
  linear : Linear f m
  packed : Span A B f A.n
  clean : ∀ {j}, m ≤ j → ClearAt B f j

namespace Rebase

theorem mono (p : Rebase A B f m) : StrictMono f := p.packed.strict
theorem before (h : Rebase A B f m) : f m ≤ B.n := (h.mono.monotone h.size).trans_eq h.width.symm
theorem inside (h : Rebase A B f m) (l : j < A.n) : f j < B.n :=
  (h.mono l).trans_eq h.width.symm
theorem below (h : Rebase A B f m) (l : f j < B.n) : j < A.n :=
  h.mono.lt_iff_lt.mp (l.trans_eq h.width)
theorem end_eq (h : Rebase A B f m) (l : m ≤ x) (w : A.n = x+1) : B.n = f x+1 :=
  h.width.trans (by rw [w,h.linear.succ l])

theorem rel (p : Rebase A B f m) (u : m ≤ j) (o : Group f i t) :
    B g t (f j) ↔ B.Foot g t (f i) ∧ A.Covered f i j g := by
  constructor
  · intro e
    obtain ⟨b,l,y⟩ := p.clean u e
    obtain rfl := y.unique o
    exact p.packed.back (p.below (bound e)) l o e
  rintro ⟨b,h,w,d⟩
  exact b.depart (p.packed.carry (bound w) w) d

theorem early (p : Rebase A B f m) (u : m ≤ j) (o : Group f i t)
    (a : B g t (f j)) (l : t < f m) : i < m := by
  have w := ((p.rel u o).mp a).1
  have d := le_of_not_gt (fun z : m < i => (o.low z).asymm l)
  rcases d.eq_or_lt with rfl|e
  · obtain ⟨b,y,z⟩ := p.clean le_rfl (w.resolve_left (fun c => l.ne c.1))
    exact (y.ne (z.unique o)).elim
  exact e

theorem injects (h : Rebase A B f m) : Injects A B f :=
  ⟨fun l => h.inside l,fun l _ => h.mono l,h.packed.carries⟩

theorem comp (h : Rebase A B f m) (t : Rebase B C s (f m)) : Rebase A C (s ∘ f) m := by
  refine ⟨h.size,t.width.trans (congrArg s h.width), h.linear.comp t.linear,
    h.packed.join t.packed (fun _ e => h.inside e),?_⟩
  intro j l g r e
  obtain ⟨b,y,c⟩ := t.clean (h.mono.monotone l) e
  obtain ⟨_,a,w,_⟩ := (t.rel (h.mono.monotone l) c).mp e
  obtain ⟨i,v,d⟩ := h.clean l w
  exact ⟨i,v,c.comp d t.mono⟩

theorem one (s : m ≤ A.n) : Rebase A A id m := by
  refine ⟨s,rfl,?_,Span.id _ _,fun _ _ _ e => ⟨_,lt e,Group.last strictMono_id _⟩⟩
  intro j l
  change j = m+(j-m); omega

theorem trim (h : Rebase A B f m) (l : m ≤ n) (u : n ≤ A.n) :
    Rebase (A.take n) (B.take (f n)) f m := by
  have r := (h.mono.monotone u).trans_eq h.width.symm
  have w : (A.take n).n = n := Nat.min_eq_left u
  refine ⟨by rw [w];exact l,?_,h.linear,?_,fun t _ _ a => h.clean t (take_bit.mp a).2⟩
  · rw [w,take_n,Nat.min_eq_left r]
  rw [w]
  exact ((h.packed.restrict u).source (take_same _ _)).target (take_same _ _).symm
    (fun _ e => h.mono e)

theorem later (h : Rebase A B f m) (l : m ≤ n) (u : n ≤ A.n) : Rebase A B f n :=
  ⟨u,h.width,h.linear.sub l,h.packed,fun t => h.clean (l.trans t)⟩

theorem build_aux (w : f m ≤ B.n) (p : Span A B f m) (h : Linear f m) (l : m ≤ n) :
    ∃ D : Table, D.n = f n ∧ Same D B (f m) ∧ Span A D f n ∧
      ∀ {j}, m ≤ j → ClearAt D f j := by
  induction l with
  | refl =>
    refine ⟨B.take (f m),Nat.min_eq_left w,take_same _ _,?_,?_⟩
    · exact p.target (take_same _ _).symm (fun _ l => p.strict l)
    intro j u k i e
    exact False.elim ((take_bit.mp e).1.not_ge (p.strict.monotone u))
  | @step n l ih =>
    obtain ⟨C,cw,a,t,r⟩ := ih
    refine ⟨t.add,(h.succ l).symm,(t.add_same.restrict (p.strict.monotone l)).trans a,t.added,?_⟩
    intro j u k i e
    rcases Nat.lt_trichotomy j n with z|eq|z
    · exact r u ((t.add_same (p.strict z)).mp e)
    · subst j; exact t.add_clear e
    have w := bound e
    rw [t.add_n] at w
    have := p.strict z; omega

theorem build (w : f m ≤ B.n) (p : Span A B f m) (h : Linear f m) (l : m ≤ A.n) :
    ∃ D : Table, Rebase A D f m ∧ Same D B (f m) := by
  obtain ⟨D,u,v,z,c⟩ := build_aux w p h l
  exact ⟨D,⟨l,u,h,z,c⟩,v⟩

end Rebase

theorem Rebase.copy_bit (p : A.Rebase B f m) (q : C.Rebase D f m)
    (pre : Same B D (f j)) (ac : col A j = col C j) (l : m ≤ j)
    (r : B h i (f j)) : D h i (f j) := by
  obtain ⟨k,u,o⟩ := p.clean l r
  obtain ⟨b,g,t,z⟩ := (p.rel l o).mp r
  exact (q.rel l o).mpr ⟨(Foot.same pre (p.mono u)).mp b,g,
    (show col C j g k from ac ▸ (show col A j g k from t)),z⟩

theorem Rebase.same_tail (h : Rebase A B f m) (t : Rebase C D f m)
    (p : Same B D (f m)) (ac : Same A C n) (l : m ≤ n) :
    Same B D (f n) := by
  induction l with
  | refl => exact p
  | @step n l ih =>
    have s := ih (ac.restrict (Nat.le_succ _))
    have e := ac.colEq (Nat.lt_succ_self _)
    rw [h.linear.succ l]
    exact s.column (fun ⦃_ _⦄ _ => ⟨h.copy_bit t s e l,t.copy_bit h s.symm e.symm l⟩)

end Table

end OmegaY.Normalization.Scale
