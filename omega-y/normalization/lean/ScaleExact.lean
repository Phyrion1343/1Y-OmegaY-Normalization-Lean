import ScaleImmediate

/-!
After the lowered columns agree through a linear tail, all corresponding copies agree through the same map.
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
theorem Linear.add (l : Linear f y) (a : y ≤ i) (d : ℕ) :
    f (i+d) = f i+d := by rw [l.diff a (Nat.le_add_right _ _)];omega

theorem Linear.commute (l : Linear f y) (o : StrictMono f) (d : ℕ) :
    push (f y) d ∘ f = f ∘ push y d := by
  funext i
  simp only [Function.comp_apply]
  rcases lt_or_ge i y with e|e
  · rw [push_left (o e),push_left e]
  rw [push_right (o.monotone e),push_right e,l.add e]

theorem Span.cancel_tail (p : A.Span B f (x+1)) (v : A.Span C (s ∘ f) (x+1))
    (l : Linear f y) (m : Linear s (f y)) (e : y ≤ x) (w : B.Span C s (f y+1)) :
    B.Span C s (f x+1) := by
  induction x,e using Nat.le_induction with
  | base => exact w
  | succ j r ih =>
    have z := ih (p.restrict (Nat.le_succ _)) (v.restrict (Nat.le_succ _))
    exact p.cancel_point v (by rw [l.succ r];exact z)
      (l.thin (Nat.lt_succ_of_le r)) (m.thin (p.strict (Nat.lt_succ_of_le r)))

theorem linear_border (l : Linear f y) (a : y < x) (n : ℕ) :
    f (border x y n) = border (f x) (f y) n := by
  unfold border
  rw [l.add a.le,l a.le,Nat.add_sub_cancel_left]

theorem Tiles.extend_across (p : Peak A x K y) (t : Tiles p.down B y x n)
    (u : Peak X (f x) L (f y)) (l : Linear f y)
    (a : Span p.down u.down f (x+1)) (z : Span B C f (border x y n+1))
    (h : Same C u.down (f x+1)) : Tiles u.down C (f y) (f x) n := by
  have yx := p.left
  have diff : f x-f y = x-y := by rw [l yx.le,Nat.add_sub_cancel_left]
  induction n with
  | zero =>
    refine ⟨h,?_⟩
    intro j b
    rw [Nat.eq_zero_of_le_zero b,zero_mul]
    exact h.symm.slide _
  | succ n ih =>
    have prev := ih (t.lower _ (Nat.le_succ n))
      (z.restrict (Nat.succ_le_succ (border_mono _ _ (Nat.le_succ _))))
    refine ⟨h,?_⟩
    intro b e
    rcases e.eq_or_lt with rfl|r
    · have s₀ := (t.block (n+1) le_rfl).join z (by
        intro i w
        unfold push border;split <;> omega)
      rw [← l.commute a.strict] at s₀
      have init := (prev.anchor u.left u.returns u.hook).start
      rw [diff] at init ⊢
      exact a.cancel_tail s₀ l (linear_shift _ _) yx.le init
    exact prev.block b (Nat.le_of_lt_succ r)

theorem Tiles.exact (p : Peak A x K y) (t : Tiles p.down B y x n)
    (u : Peak X (f x) L (f y)) (l : Linear f y)
    (a : Span p.down u.down f (x+1))
    (c : Tiles u.down C (f y) (f x) n) : Span B C f (border x y n+1) := by
  have z := l.succ p.left.le
  have v := border_ge x y n
  obtain ⟨D,_,h,g,_⟩ := Rebase.build_aux (by rw [z,u.down_n])
    (a.source t.start) (l.sub (Nat.le_succ_of_le p.left.le))
    (Nat.succ_le_succ v)
  rw [z] at h
  have w := (t.extend_across p u l a g h).agree c u.left
  exact g.target w (fun _ b => Nat.lt_succ_of_le
    ((a.strict.monotone (Nat.le_of_lt_succ b)).trans_eq (linear_border l p.left n)))

theorem Tiles.rebase (p : Peak A x K y) (t : Tiles p.down B y x n)
    (u : Peak X (f x) L (f y)) (l : Linear f y)
    (a : Span p.down u.down f (x+1)) (c : Tiles u.down C (f y) (f x) n)
    (lin : Linear f m) (cut : m ≤ x) (one : Single f m)
    (wb : B.n = border x y n+1) (wc : C.n = border (f x) (f y) n+1) :
    Rebase B C f m := by
  have v := border_ge x y n
  refine ⟨by omega,?_,lin,?_,?_⟩
  · rw [wb,wc,l.succ (p.left.le.trans v),linear_border l p.left]
  · rw [wb]; exact t.exact p u l a c
  intro j e
  rcases e.eq_or_lt with rfl|b
  · exact one.clear
  exact (lin.thin b).clear

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Tiles.exact
