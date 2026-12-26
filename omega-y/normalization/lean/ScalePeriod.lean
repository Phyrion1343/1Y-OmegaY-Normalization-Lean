import ScalePositions

/-!
Stretching across any positive number of complete blocks.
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
theorem slide_sum (s : Slide A B y d n) (t : Slide B C y e m)
    (l : ∀ j, j < n → push y d j < m) : Slide A C y (d+e) n := by
  have u := s.join t l
  rw [shift_pair le_rfl (Nat.le_add_right _ _)] at u
  exact u

theorem Same.cuts (e : Same A B m) (l : m ≤ A.n) (r : m ≤ B.n) :
    A.take m = B.take m :=
  ((take_same A m).trans (e.trans (take_same B m).symm)).eq
    (Nat.min_eq_left l) (Nat.min_eq_left r)

theorem Tiles.anchorSelf (t : A.Tiles B a x n) (p : a < x)
    (s : A.Return a x) (r : A.Hook a x) : Anchor B B a ((n+1)*(x-a)) := by
  have b := t.anchor p s r
  have e := t.start.colEq (Nat.lt_succ_of_lt p)
  exact ⟨.refl _ _,by rw [e]; exact b.root,fun i l v => ⟨rfl,(b.mid i l v).2⟩⟩

variable {p : Peak A x P y}

theorem Tiles.period (h : Tiles p.down B y x n) (yx : y < x) (a : 0 < k) (b : j+k ≤ n) :
    Slide B B y (k*(x-y)) (border x y j+1) := by
  cases k with
  | zero => omega
  | succ k =>
    have w := border_ge x y j
    have r := (h.lower k (by omega)).anchorSelf yx p.returns p.hook
    obtain ⟨C,_,s,t,_⟩ := r.extend (show y ≤ border x y j by omega)
    have e : Tiles p.down C y x (j+(k+1)) := by
      refine ⟨(s.restrict (by rw [← border_succ yx];have := border_ge x y k;omega)).trans h.start,?_⟩
      intro u hu
      rcases Nat.lt_or_ge u (k+1) with l|l
      · apply (h.block u (by omega)).target s.symm
        intro i g
        have z := Nat.mul_le_mul_right (x-y) (show u+1 ≤ k+1 by omega)
        rw [Nat.succ_mul u] at z
        unfold push; split <;> omega
      have z := Nat.mul_le_mul_right (x-y) (show u-(k+1) ≤ j by omega)
      have q := slide_sum (h.block (u-(k+1)) (by omega)) t (by
        intro i g; unfold push border; split <;> omega)
      rw [← Nat.add_mul,Nat.sub_add_cancel l] at q
      exact q
    apply t.target (e.agree (h.lower _ b) yx)
    intro i l
    unfold push border at *
    rw [Nat.add_mul j]; split <;> omega

theorem Tiles.joint (t : Tiles A B y x n) (l : j+1 ≤ n) (b : A.BelowCol y x) :
    B.BelowCol (border x y j) (border x y (j+1)) := by
  have e := b.left
  obtain ⟨g,u⟩ := b
  have z := (t.block _ l).carry (Nat.lt_succ_self _) u
  rw [push_at,push_right e.le,← border_succ e] at z
  exact ⟨_,z⟩

theorem Tiles.returns (t : Tiles p.down B y x n) (l : j ≤ n)
    (u : p.down.BelowCol i x) : B.BelowCol i (border x y j) := by
  rcases lt_or_ge i y with a|a
  · obtain ⟨g,b⟩ := u
    exact ⟨_,((t.block _ l).late (Nat.lt_succ_self _) p.left.le a).mpr b⟩
  have b := p.hook a u
  induction j with
  | zero =>
    obtain ⟨g,e⟩ := u
    simp only [border,zero_mul,add_zero]
    exact ⟨_,(t.start (Nat.lt_succ_self _)).mpr e⟩
  | succ j ih => exact (ih (by omega)).trans (t.joint l b)

theorem Tiles.returns_at (t : Tiles A B y x n) (a : 0 < j) (l : j ≤ n)
    (u : A.BelowCol y x) : B.BelowCol x (border x y j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with r|r
    · subst j; simpa [border] using t.joint l u
    exact (ih r (by omega)).trans (t.joint l u)

end Table

end OmegaY.Normalization.Scale
