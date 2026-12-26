import ScaleIncoming

/-!
Composition, restriction and independence of the unused suffix for
grouped maps.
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
namespace Span

protected theorem id (A : Table) (n : ℕ) : Span A A id n := by
  refine ⟨strictMono_id,?_,?_,?_⟩
  · intro h i j _ b
    simpa using b
  · intro g i t j _ _ c v
    have k : t = i := c.cap.eq_or_lt.elim id fun l =>
      False.elim ((c.low l).ne rfl)
    subst t
    exact ⟨.self (loc v),g,v,by simp⟩
  intro i _ g l
  exact ⟨g,l,by simpa only [Addr.map_id] using Round.same strictMono_id l.valid⟩

theorem source (p : A.Span B f n) (e : Same C A n) : C.Span B f n := by
  refine ⟨p.strict,fun l v => p.carry l ((e l).mp v),?_,?_⟩
  · intro g i t j l y c b
    obtain ⟨m,h,w,z⟩ := p.back l y c b
    exact ⟨m,h,(e l).mpr w,z⟩
  intro i l g v
  obtain ⟨h,s,b⟩ := p.round l v
  exact ⟨h,(e.loc l).mpr s,b⟩

theorem target (p : A.Span B f n) (e : Same B C m)
    (b : ∀ j, j < n → f j < m) : A.Span C f n := by
  refine ⟨p.strict,fun l v => (e (b _ l)).mp (p.carry l v),?_,?_⟩
  · intro g i t j l y c v
    obtain ⟨r,u⟩ := p.back l y c ((e (b _ l)).mpr v)
    have z := b i (y.trans l)
    exact ⟨r.imp (And.imp_right (e.loc z).mp) (e z).mp,u⟩
  intro i l g v
  exact p.round l ((e.loc (b i l)).mpr v)

theorem loc_map (p : A.Span B f n) (l : i < n) (v : Loc A i h) :
    Loc B (f i) (h.map f) := by
  refine ⟨(Addr.map_valid p.strict).mpr v.valid,?_⟩
  rcases v.atCol with r|⟨P,k,rfl,t⟩
  · rw [Addr.q_map v.pos]
    exact .inl (p.carry l r)
  refine .inr ⟨P.map f,k,rfl,?_⟩
  rcases t with rfl|b
  · exact .inl rfl
  rw [Addr.q_map (pos b)]
  exact .inr (p.carry l b)

theorem loc_iff (p : A.Span B f n) (l : i < n) :
    Loc B (f i) (h.map f) ↔ Loc A i h := by
  refine ⟨fun v => ?_,p.loc_map l⟩
  obtain ⟨g,t,r⟩ := p.round l v
  have e := r.unique (Round.same p.strict ((Addr.map_valid p.strict).mp v.valid))
  exact e ▸ t

theorem join (p : A.Span B f n) (q : B.Span C s m)
    (b : ∀ j, j < n → f j < m) : A.Span C (s ∘ f) n := by
  refine ⟨q.strict.comp p.strict,?_,?_,?_⟩
  · intro h i j l v
    rw [← Addr.map_map]
    exact q.carry (b j l) (p.carry l v)
  · intro g i t j l y d v
    obtain ⟨r,e,o⟩ := d.factor q.strict
    have rj := e.cap.trans_lt (p.strict y)
    obtain ⟨z,u,h,k⟩ := q.back (b j l) rj o v
    obtain ⟨a,c,m',w⟩ := p.back l y e h
    refine ⟨?_,c,m',?_⟩
    · change C.Foot g t (s (f i))
      rcases a with ⟨rfl,_⟩|x
      · exact z
      exact .inr (z.depart (q.carry (b i (y.trans l)) x) k)
    rw [← Addr.map_map]
    exact k.trans ((Addr.strict q.strict).monotone w)
  intro i l g v
  obtain ⟨u,v',r⟩ := q.round (b i l) v
  obtain ⟨h,t,z⟩ := p.round l v'
  exact ⟨h,t,r.comp z p.strict q.strict⟩

end Span

theorem slide_zero (A : Table) (a n : ℕ) : A.Slide A a 0 n := by
  have e : push a 0 = id := by funext i; simp [push]
  unfold Slide
  rw [e]
  exact Span.id _ _

theorem Same.slide (e : Same A B n) (a : ℕ) : A.Slide B a 0 n := by
  apply (slide_zero A a n).target e
  intro j t
  simp [push,t]

abbrev border (x a n : ℕ) := x+n*(x-a)

structure Tiles (A B : Table) (a x n : ℕ) : Prop where
  start : Same B A (x+1)
  block : ∀ b, b ≤ n → A.Slide B a (b*(x-a)) (x+1)

theorem Tiles.initial (A : Table) (a x : ℕ) : A.Tiles A a x 0 := by
  refine ⟨Same.refl _ _,?_⟩
  intro b l
  rw [Nat.eq_zero_of_le_zero l,zero_mul]
  exact slide_zero _ _ _

theorem Tiles.earlier (v : A.Tiles B a x n)
    (s : Same C B (border x a n + 1)) : A.Tiles C a x n := by
  refine ⟨(s.restrict (by unfold border; omega)).trans v.start,?_⟩
  intro k l
  apply (v.block k l).target s.symm
  intro j t
  have z := Nat.mul_le_mul_right (x-a) l
  unfold push border
  split <;> omega

theorem Tiles.lower (v : A.Tiles B a x n) (k : ℕ) (l : k ≤ n) : A.Tiles B a x k :=
  ⟨v.start,fun b y => v.block b (y.trans l)⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Span.join
