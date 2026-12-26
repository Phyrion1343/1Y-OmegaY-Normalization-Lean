import ScaleUnique

/-!
Iterating a cut. Either the root is an ancestor of the seam,
or the whole intervening segment is skipped. This condition supplies
exactly the local comparisons needed for another copy.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {f s : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
def Hook (A : Table) (a x : ℕ) : Prop :=
  ∀ ⦃i⦄, a ≤ i → A.BelowCol i x → A.BelowCol a x

def Return (A : Table) (a x : ℕ) : Prop := Agree (col A a) (col A x) a

theorem Peak.hook (p : A.Peak x h a) : p.down.Hook a x := by
  rintro i l ⟨g,s⟩
  obtain ⟨b,e⟩ := (p.right_iff l).mp s
  obtain ⟨k,r,z⟩ := common p.bit (dest b)
  exact ⟨k,(p.right_iff le_rfl).mpr ⟨r,z.trans_lt e⟩⟩

theorem Peak.returns (p : A.Peak x h a) : p.down.Return a x :=
  fun ⦃_ _⦄ l => (p.down_same p.left).trans (p.left_iff l).symm

theorem Tiles.reach (e : A.Tiles B a x n) (v : A.BelowCol a x) :
    B.BelowCol a (border x a n) := by
  have l := v.left
  obtain ⟨h,p⟩ := v
  induction n with
  | zero =>
    simp only [border,zero_mul,add_zero]
    exact ⟨h,(e.start (Nat.lt_succ_self _)).mpr p⟩
  | succ n ih =>
    have r := ih (e.lower _ (Nat.le_succ n))
    rw [border_succ l] at r
    have s := (e.block _ le_rfl).carry (Nat.lt_succ_self _) p
    rw [push_at,push_right l.le] at s
    exact r.trans ⟨_,s⟩

theorem Tiles.hook (e : A.Tiles B a x n) (l : a < x) (u : A.Hook a x) :
    B.Hook a (border x a n) := by
  rintro i y ⟨g,s⟩
  have b := e.block _ le_rfl
  let z := n*(x-a)
  have t : B g i (push a z x) := by rw [push_right l.le]; exact s
  obtain ⟨j,r,w⟩ := Span.push_range l (lt t)
  obtain ⟨_,h,f,_⟩ := b.back (Nat.lt_succ_self x) r w t
  have aj : a ≤ j := le_of_not_gt fun m =>
    (m.not_ge (y.trans (w.cap.trans_eq (push_left m))))
  exact e.reach (u aj ⟨h,f⟩)

theorem Tiles.anchor (e : A.Tiles B a x n) (l : a < x)
    (r : A.Return a x) (u : A.Hook a x) : Anchor A B a ((n+1)*(x-a)) := by
  refine ⟨e.start.symm.restrict (by omega),?_,?_⟩
  · rw [← border_succ l]
    exact fun ⦃_ _⦄ t => (r t).trans (e.past l t).symm
  intro i y f
  rw [← border_succ l] at f
  refine ⟨e.start.colEq (Nat.lt_succ_of_lt l),?_⟩
  rcases y.eq_or_lt with rfl|t
  · exact .inl rfl
  exact .inr (.inr ((e.hook l u y f).chain f t))

theorem Tiles.next (e : A.Tiles B a x n) (l : a < x)
    (r : A.Return a x) (u : A.Hook a x) :
    ∃ C : Table, Same C B (border x a n+1) ∧ A.Tiles C a x (n+1) ∧
      C.n = border x a (n+1)+1 ∧ (A.Ordered → B.Ordered → C.Ordered) := by
  obtain ⟨C,w,s,p,o⟩ := (e.anchor l r u).extend l.le
  rw [← border_succ l] at s
  have v := e.earlier s
  refine ⟨C,s,⟨v.start,?_⟩,w,o⟩
  intro k t
  rcases t.eq_or_lt with rfl|k'
  · exact p
  exact v.block _ (Nat.le_of_lt_succ k')

theorem Peak.complete (p : A.Peak x h a) (n : ℕ) :
    ∃ B : Table, p.down.Tiles B a x n ∧ B.n = border x a n + 1 ∧
      (A.Ordered → B.Ordered) := by
  induction n with
  | zero =>
    exact ⟨_,Tiles.initial _ _ _,by simp [border],fun o => o.down p⟩
  | succ n ih =>
    obtain ⟨B,e,_,z⟩ := ih
    obtain ⟨C,_,t,w,o⟩ := e.next p.left p.returns p.hook
    exact ⟨C,t,w,fun y => o (y.down p) (z y)⟩

theorem Peak.build (p : A.Peak x h a) (n : ℕ) :
    ∃ B : Table, p.down.Tiles B a x n ∧ B.n = border x a n+1 := by
  obtain ⟨B,t,w,_⟩ := p.complete n
  exact ⟨B,t,w⟩

/-- No step is allowed out of the empty table. -/
inductive Goes : Table → Table → Prop
  | pop {A : Table} {x} (width : A.n = x+1) (last : Blank A x) :
      Goes (A.take x) A
  | copy {A B : Table} {x h a n} (width : A.n = x+1)
      (p : Peak A x h a) (t : Tiles p.down B a x n) (wide : border x a n ≤ B.n) :
      Goes (B.take (border x a n)) A

theorem Peak.move (p : Peak A x h a) (w : A.n = x+1) (n : Nat) :
    ∃ B, Goes B A ∧ B.n = border x a n ∧
      ∃ C, Tiles p.down C a x n ∧ Same B C (border x a n) := by
  obtain ⟨C,t,e⟩ := p.build n
  have v : border x a n ≤ C.n := by omega
  exact ⟨_,.copy w p t v, Nat.min_eq_left v, C,t,take_same _ _⟩

theorem goes_take (w : A.n = x+1) : Goes (A.take x) A := by
  rcases split_last A x with b|⟨g,y,p⟩
  · exact .pop w b
  · have e := p.move w 0
    simp only [border,Nat.zero_mul,Nat.add_zero] at e
    obtain ⟨B,t,l,C,h,c⟩ := e
    have et : A.take x = B :=
      take_eq ((c.trans (h.start.restrict (Nat.le_succ _))).trans p.down_same).symm (by omega) l
    rw [et]; exact t

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Peak.build
