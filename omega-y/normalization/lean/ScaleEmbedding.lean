import ScaleEquiv

/-!
A one-way ancestry embedding need only be strictly increasing on
the old finite word. Every coordinate of a used address lies inside
that domain.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
def Carries (A B : Table) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ ⦃h i j⦄, j < n → A h i j → B (h.map f) (f i) (f j)

structure Injects (A B : Table) (f : ℕ → ℕ) : Prop where
  bound : ∀ {i}, i < A.n → f i < B.n
  inc : ∀ {i j}, i < j → j < A.n → f i < f j
  maps : Carries A B f A.n

def Into (A B : Table) := ∃ f, Injects A B f

theorem addr_eq (p : A h i j) (e : ∀ k, k < j → f k = s k) : h.map f = h.map s :=
  Addr.map_congr (valid p) fun k l => e k (l.trans_le ((size p).trans (lt p)))

namespace Injects

theorem apply (u : Injects A B f) (a : A h i j) : B (h.map f) (f i) (f j) :=
  u.maps (Table.bound a) a

theorem mono (u : Injects A B f) (l : i ≤ j) (s : j < A.n) : f i ≤ f j := by
  rcases l.eq_or_lt with rfl|e
  · exact le_rfl
  exact (u.inc e s).le

theorem relabel (p : Injects A B f) (a : Same A' A A'.n) (b : Same B' B B'.n)
    (w : A'.n ≤ A.n) (t : ∀ {i}, i < A'.n → f i < B'.n) : Injects A' B' f :=
  ⟨t,fun l s => p.inc l (s.trans_le w),
    fun ⦃_ _ _⦄ l e => (b (t l)).mpr (p.apply ((a l).mp e))⟩

theorem comp (u : Injects A B f) (e : Injects B C s) : Injects A C (s ∘ f) :=
  ⟨fun hi => e.bound (u.bound hi),fun t l => e.inc (u.inc t l) (u.bound l),
    fun ⦃_ _ _⦄ _ b => by rw [← Addr.map_map]; exact e.apply (u.apply b)⟩

theorem extend (p : Injects A B f) :
    ∃ s, StrictMono s ∧ ∀ i, i < A.n → s i = f i := by
  let s := fun i => if i < A.n then f i else B.n+i
  refine ⟨s,?_,fun i l => if_pos l⟩
  intro i j l
  unfold s
  split_ifs with a b
  · exact p.inc l b
  · have := p.bound a
    omega
  · omega
  omega

theorem addr_lt (p : Injects A B f) (v : A h i j) (w : A g k t) :
    h.map f < g.map f ↔ h < g := by
  obtain ⟨s,m,e⟩ := p.extend
  rw [← addr_eq v (f:=s) (s:=f) (fun r l => e r (l.trans (Table.bound v))),
      ← addr_eq w (f:=s) (s:=f) (fun r l => e r (l.trans (Table.bound w)))]
  exact (Addr.strict m).lt_iff_lt

theorem lower (p : Injects A B f) (px : Peak A x h a)
    (pu : Peak B y g b) (ws : A.n = x+1) (last : f x = y)
    (off : ¬ (h.map f = g ∧ f a = b)) : Injects A pu.down f := by
  have hx : x < A.n := px.bound
  have l : ∀ {j}, j < A.n → f j < y+1 := by
    intro j t
    rw [← last]
    exact Nat.lt_succ_of_le (p.mono (by omega) hx)
  refine ⟨fun e => l e,p.inc,?_⟩
  intro k i j hj u
  have e := p.apply u
  rcases Nat.eq_or_lt_of_le (by omega : j ≤ x) with eq|t
  · subst j
    rw [last] at e ⊢
    rcases lt_or_ge (f i) b with z|z
    · exact (pu.left_iff z).mpr ((branch pu.bit z (pu.high e).1).mp e)
    refine (pu.right_iff z).mpr ⟨e,(pu.high e).1.lt_of_ne ?_⟩
    intro r
    have c := p.apply px.bit
    rw [last] at c
    have d : k = h := (px.high u).1.eq_of_not_lt fun y =>
      (pu.high c).1.not_gt (r.symm.trans_lt ((p.addr_lt u px.bit).mpr y))
    subst k
    exact off ⟨r,le_antisymm ((pu.high c).2 r)
      (z.trans (p.mono ((px.high u).2 rfl) (px.left.trans hx)))⟩
  exact (pu.down_same (show f j < y by rw [← last]; exact p.inc t hx)).mpr e

theorem both_down (p : Injects A B f) (px : Peak A x h a)
    (pu : Peak B y (h.map f) (f a)) (last : f x = y) : Injects px.down pu.down f := by
  have hx := px.bound
  refine ⟨?_,fun l s => p.inc l ((Nat.le_of_lt_succ s).trans_lt hx),?_⟩
  · intro i e
    rw [pu.down_n,← last]
    exact Nat.lt_succ_of_le (p.mono (Nat.le_of_lt_succ e) hx)
  intro k i j hj u
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|t
  · rw [last]
    rcases lt_or_ge i a with s|s
    · exact (pu.left_iff (p.inc s (px.left.trans hx))).mpr (p.apply ((px.left_iff s).mp u))
    obtain ⟨e,b⟩ := (px.right_iff s).mp u
    exact (pu.right_iff (p.mono s ((lt e).trans hx))).mpr
      ⟨last ▸ p.apply e,(p.addr_lt e px.bit).mpr b⟩
  exact (pu.down_same ((p.inc t hx).trans_eq last)).mpr (p.apply ((px.down_same t).mp u))
end Injects

theorem Into.refl (A : Table) : Into A A :=
  ⟨id,fun g => g,fun h _ => h,fun ⦃_ _ _⦄ _ a => by simpa using a⟩
theorem Into.trans (u : Into A B) (v : Into B C) : Into A C := by
  obtain ⟨f,x⟩ := u
  obtain ⟨s,y⟩ := v
  exact ⟨_,x.comp y⟩

theorem Span.into (p : Span A B f n) (w : A.n = n) (e : ∀ i, i < n → f i < B.n) :
    Into A B :=
  ⟨f,fun t => e _ (w ▸ t),fun l _ => p.strict l,fun ⦃_ _ _⦄ t => p.carry (w ▸ t)⟩

end Table

end OmegaY.Normalization.Scale
