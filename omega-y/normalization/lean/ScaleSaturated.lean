import ScalePressure

/-!
Saturation at the second anchor. To the right, every strictly lower address comes from the projected front, even after an arbitrary permitted change of background.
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
variable {p : Peak A x K a}
local notation "ν" => push (f a) d

structure Saturated (p : Peak A x K a) (X : Table) (d : Nat) : Prop where
  left : A.n = x+1
  right : X.n = x+d+1
  active : Peak X (x+d) K (a+d)
  link : X K a (a+d)
  degree : K.deg = 0
  before : Same X A (a+1)
  slide : Slide A X a d x
  tail : ∀ {g i}, a ≤ i → X g (i+d) (x+d) → g < K →
    p.down.Covered (push a d) i x g

theorem Slice.saturated (t : Slice p X D Y a d) (z : Slice p U D Y a d)
    (u : Peak X (x+d) K (a+d)) (e : u.down = U) (l : X K a (a+d))
    (deg : K.deg = 0) : Saturated p X d := by
  subst U
  refine ⟨t.left,t.width,u,l,deg,t.pre,t.slide,?_⟩
  have q : ∀ g, u.down g (a+d) (x+d) ↔ D g (a+d) (x+d) := by
    rcases z.classify with b|b
    · unfold Hit at b
      rw [push_at] at b
      rcases b with h|⟨_,_,_,h⟩
      · exact ((u.edge_iff.mp h).2.not_ge (map_up t.ceil.strict _)).elim
      exact ((u.edge_iff.mp h).2.false).elim
    exact b.2.2.2
  intro g i r b k
  have ix := lt b
  have w := (u.right_iff (Nat.add_le_add_right r _)).mpr ⟨b,k⟩
  have c : D g (μ i) (μ x) := by
    rw [push_right r,t.fx]
    rcases r.eq_or_lt with rfl|r
    · exact (q _).mp w
    exact (z.right (by rw [push_at];omega)).mpr w
  exact (t.floor.back (Nat.lt_succ_self _) (by omega) (Group.last t.floor.strict _) c).2

namespace Saturated

theorem positive (t : Saturated p X d) : 0 < d := by have := lt t.link;omega

theorem tail_after (t : Saturated p X d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : Linear f a)
    (h : Slide B Y (f a) d (f x))
    (v : f a ≤ i) (z : Y g (i+d) (f x+d)) (low : g < K.map f) :
    (b.peak p.left p).down.Covered (ν) i (f x) g := by
  have j := l.back v
  generalize a+(i-f a) = r at j
  subst i
  have ar := b.mono.le_iff_le.mp v
  have xr := lt z
  have rx : r < x := b.mono.lt_iff_lt.mp (by omega)
  have ex := l.add p.left.le d
  have er := l.add ar d
  rw [← ex,← er] at z
  obtain ⟨_,k,s,u⟩ := c.packed.back (bound t.active.bit) (Nat.add_lt_add_right rx d)
    (Group.last c.mono _) z
  rcases (t.active.high s).1.eq_or_lt with e|e
  · have eq : r = a := by have := (t.active.high s).2 e; omega
    subst r
    have o := loc z
    rw [l.add (Nat.le_refl _),← push_at] at o
    obtain ⟨k,m,w⟩ := h.round (b.mono p.left) o
    have kk : k ≤ g := (w.iff_le h.strict o.valid).mp (map_up h.strict _)
    exact ⟨k,(b.peak p.left p).edge_iff.mpr ⟨m,kk.trans_lt low⟩,w.cap⟩
  obtain ⟨w,t',v'⟩ := t.tail ar s e
  refine ⟨_,(b.injects.both_down p (b.peak p.left p) rfl).apply t',?_⟩
  rw [← commute_map l b.mono]
  exact u.trans ((Addr.strict b.mono).monotone v')

theorem after (t : Saturated p X d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d) :
    Saturated (b.peak p.left p) Y d := by
  have ax := p.left
  have j : a+1 ≤ x+d := by omega
  have h := Rebase.transport_slide t.slide b c l pre gap ⟨K,t.link⟩ ax
    (by rw [t.left];omega) (by rw [t.right];omega) t.before
  have fx := l.add ax.le d
  have fa := l.add (Nat.le_refl _) d
  refine ⟨b.end_eq ax t.left,?_,?_,?_,by rw [Addr.deg_map,t.degree],pre,h,
    fun v z r => t.tail_after b c l h v z r⟩
  · rw [c.end_eq j t.right,fx]
  · rw [← fx,← fa];exact c.peak j t.active
  · rw [← fa];exact c.injects.apply t.link

end Saturated

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.saturated
#print axioms OmegaY.Normalization.Scale.Table.Saturated.after
