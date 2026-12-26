import ScaleRank

/-!
A grouped address has the expected maximal bit whenever the last
column is not split. For decrement, check the inserted part at the
root and the open interval just before the maximal address.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
def Single (f : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ ⦃t⦄, t < f x → ∃ i, i < x ∧ Group f i t

theorem Single.push (l : a < x) (d : ℕ) : Single (OneY.Normalization.push a d) x :=
  fun ⦃_⦄ y => Span.push_range l y

def OpenBelow (A B : Table) (f : ℕ → ℕ) (a : ℕ) (h : Addr) : Prop :=
  ∀ ⦃g⦄, Loc B (f a) g → g < h.map f →
    ∃ u, Loc A a u ∧ u < h ∧ g ≤ u.map f

def StopBelow (A B : Table) (f : ℕ → ℕ) (a : ℕ) (h : Addr) : Prop :=
  ∀ ⦃g t⦄, Group f a t → B g t (f a) →
    ∃ u, Loc A a u ∧ u < h ∧ g ≤ u.map f

theorem OpenBelow.stop (e : OpenBelow A B f a h)
    (l : ∀ ⦃g t⦄, Group f a t → B g t (f a) → g < h.map f) :
    StopBelow A B f a h := fun ⦃_ _⦄ c u => e (dest u) (l c u)

theorem OpenBelow.of_degree (r : Rounding A B f a) (m : StrictMono f) (v : h.Valid)
    (d : 0 < h.deg) : OpenBelow A B f a h := by
  intro g s t
  obtain ⟨b,u,y,l⟩ := r.iff_le m s v t.le
  refine ⟨b,u,l.lt_of_ne ?_,y.cap⟩
  rintro rfl
  exact d.ne' (y.new t.ne).2

namespace Span
theorem peak (s : A.Span B f (x+1)) (e : Single f x)
    (p : A.Peak x h a) : B.Peak (f x) (h.map f) (f a) := by
  refine ⟨s.carry (Nat.lt_succ_self _) p.bit,?_⟩
  intro g t v
  obtain ⟨i,l,o⟩ := e (lt v)
  obtain ⟨_,k,y,z⟩ := s.back (Nat.lt_succ_self _) l o v
  have m := Addr.strict s.strict
  refine ⟨z.trans (m.monotone (p.high y).1),?_⟩
  intro u
  have kh := le_antisymm (p.high y).1 (m.le_iff_le.mp (u.symm.trans_le z))
  exact o.cap.trans (s.strict.monotone ((p.high y).2 kh))

theorem down (s : A.Span B f (x+1)) (e : Single f x)
    (p : A.Peak x h a) (q : B.Peak (f x) (h.map f) (f a))
    (z : StopBelow A B f a h) (b : OpenBelow A B f a h) :
    p.down.Span q.down f (x+1) := by
  have pre := ((s.restrict (Nat.le_succ x)).source p.down_same).target q.down_same.symm
    (fun _ y => s.strict y)
  refine pre.grow ?_ ?_ (fun v => e v)
  · intro g i v
    rcases lt_or_ge i a with l|l
    · exact (q.left_iff (s.strict l)).mpr (s.carry (Nat.lt_succ_of_le p.left.le)
        ((p.left_iff l).mp v))
    obtain ⟨u,t⟩ := (p.right_iff l).mp v
    exact (q.right_iff (s.strict.monotone l)).mpr
      ⟨s.carry (Nat.lt_succ_self _) u,Addr.strict s.strict t⟩
  intro g i t l r v
  rw [Foot.same q.down_same (s.strict l)]
  rcases lt_trichotomy i a with y|rfl|y
  · have m := (q.left_iff (r.cap.trans_lt (s.strict y))).mp v
    obtain ⟨u,k,w,z⟩ := s.back (Nat.lt_succ_of_le p.left.le) y r m
    exact ⟨u,k,(p.left_iff y).mpr w,z⟩
  · rcases r.cap.eq_or_lt with rfl|y
    · obtain ⟨u,k⟩ := (q.right_iff le_rfl).mp v
      obtain ⟨c,g',d,m⟩ := b (loc u) k
      exact ⟨.self (loc u),c,p.edge_iff.mpr ⟨g',d⟩,m⟩
    have u := (q.left_iff y).mp v
    obtain ⟨c,g',d,m⟩ := z r u
    exact ⟨.inr u,c,p.edge_iff.mpr ⟨g',d⟩,m⟩
  obtain ⟨u,k,w,m⟩ := s.back (Nat.lt_succ_self _) l r ((q.far_iff (r.low y)).mp v)
  exact ⟨u,k,(p.far_iff y).mpr w,m⟩
end Span

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Span.down
