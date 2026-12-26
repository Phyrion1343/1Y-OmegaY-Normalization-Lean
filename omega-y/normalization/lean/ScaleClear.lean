import ScaleTraceCut

/-!
An insertion-free ceiling is checked at a single group. It then controls the decrement at every column to its right.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
def Clear (B : Table) (f : ℕ → ℕ) (K : Addr) : Prop :=
  ∀ ⦃g⦄, Loc B (f K.q) g → Round f g K → g = K.map f

theorem Loc_round (t : Loc B i g) (m : StrictMono f) : ∃ k, Round f g k := by
  rcases t.trace_new m with ⟨h,v,rfl⟩|⟨h,_,s,_⟩
  · exact ⟨h,Round.same m v⟩
  exact ⟨h,s⟩

theorem Clear.of_group (m : StrictMono f)
    (p : ∀ {g}, Group f K.q g.q → B g g.q (f K.q) → Round f g K → False) : Clear B f K := by
  intro g t r
  rcases t.trace_new m with ⟨h,v,rfl⟩|⟨h,u,z,l,_,_,_,e,k,w⟩
  · rw [r.unique (Round.same m v)]
  obtain rfl := r.unique z
  exact (p e (l.source k) w).elim

theorem Clear.at_col (c : Clear B f K) (z : Span A B f n)
    (l : i < n) (b : K.q ≤ i) (t : Loc B (f i) g) (r : Round f g K) : g = K.map f := by
  rcases t.trace_new z.strict with ⟨h,v,rfl⟩|⟨h,u,q,w,_,_,_,o,e,k⟩
  · rw [r.unique (Round.same z.strict v)]
  obtain rfl := r.unique q
  have d : Loc B (f K.q) u := by
    rcases b.eq_or_lt with rfl|s
    · exact w
    exact (z.back l s o (w.source (e.trans (z.strict s)))).1.arrive
  have m := c d k
  have b' := d.pos
  have v : K ≠ .sky := by intro v;rw [v] at m;exact b' m
  exact (e.ne (by rw [m,Addr.q_map v])).elim

theorem Clear.same (h : Clear B f K) (e : Same Y B (f K.q+1)) :
    Clear Y f K := fun ⦃_⦄ t => h ((e.loc (Nat.lt_succ_self _)).mp t)

theorem Clear.high (m : StrictMono f) (l : Linear f a) (r : a < K.q) : Clear B f K := by
  apply Clear.of_group m
  intro g o t _
  obtain ⟨j,y,p⟩ := l.thin r (lt t)
  exact y.ne (p.unique o)

theorem Clear.degree (h : 0 < K.deg) : Clear B f K := by
  intro g _ r
  by_contra y
  exact h.ne' (r.new y).2

theorem Clear.one (B : Table) (K : Addr) : Clear B id K :=
  Clear.of_group strictMono_id (fun {_} o t _ => (o.low (lt t)).ne rfl)

theorem Clear.comp (p : Clear B f K) (q : Clear C s (K.map f)) (m : StrictMono f)
    (z : Span B C s n) (j : f K.q < n) : Clear C (s ∘ f) K := by
  intro g t r
  obtain ⟨u,l,b⟩ := z.round j t
  obtain ⟨v,w⟩ := Loc_round l m
  obtain rfl := r.unique (b.comp w m z.strict)
  have h := p l w
  subst u
  by_cases e : K = .sky
  · subst K
    exact Classical.byContradiction fun k => (r.new k).1 rfl
  rw [← Addr.map_map]
  exact q (by rw [Addr.q_map e];exact t) b

theorem Clear.open_below (c : Clear B f K) (s : Span A B f n) (l : i < n)
    (v : Loc A i K) : OpenBelow A B f i K := by
  intro g t p
  obtain ⟨u,w,r,y⟩ := (s.round l).iff_le s.strict t v.valid p.le
  refine ⟨u,w,y.lt_of_ne ?_,r.cap⟩
  rintro rfl
  exact p.ne (c.at_col s l v.root t r)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Clear.at_col
#print axioms OmegaY.Normalization.Scale.Table.Clear.comp
