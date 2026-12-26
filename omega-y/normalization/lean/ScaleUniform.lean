import ScalePair

/-!
Comparisons valid under all reattachments of the common prefix.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
variable {g₁ : ℕ → ℕ}
namespace Uniform
theorem trans (u : Uniform A B m) (v : Uniform B C m) (s : m ≤ B.n)
    (h : Same B A m) : Uniform A C m := by
  intro X Z f a c xz
  obtain ⟨Y,b,t⟩ := a.change s h
  exact le_trans (u a b t.symm) (v b c (t.trans xz))

theorem smaller (u : Uniform A B n) (l : m ≤ n) (a : n ≤ A.n) (b : n ≤ B.n)
    (s : Same A B n) : Uniform A B m := by
  intro X Y f x y h
  exact u (x.later l a) (y.later l b) (x.same_tail y h s l)

theorem insert (u : Uniform A B m) (a : Ins A X m d) (b : Ins B Y m d)
    (s : Same X Y (m+d)) : Uniform X Y m := by
  have v : Uniform X Y (m+d) := by
    have z := u.change a.rebase b.rebase
    rwa [push_at] at z
  exact v.smaller (by omega) (by have := a.size; rw [a.width]; omega)
    (by have := b.size; rw [b.width]; omega) s

theorem initial (s : Same A B A.n) (w : A.n ≤ B.n) (m : Nat) : Uniform A B m := by
  intro X Y f a b p
  exact (a.same_tail b p s a.size).symm.le (by rw [b.width]; exact a.mono.monotone w) a.width

theorem refl (A : Table) (m : Nat) : Uniform A A m :=
  initial (Same.refl _ _) (Nat.le_refl _) m

theorem fixed (h : Injects A B g₁) (_a : m ≤ A.n)
    (l : ∀ i, i < m → g₁ i = i) (r : ∀ i, m ≤ i → i < A.n → m ≤ g₁ i) :
    Uniform A B m := by
  intro X Y f b c s
  have u := b.lift_embedding (h.comp c.injects) (by
    intro i e
    change f i = f (g₁ i)
    rw [l i e]) (fun i u v => b.mono.monotone (r i u v)) c.before s
  exact Into.le ⟨_,u⟩

theorem duplicate (a : Ins A B m d) (s : Same B A (m+d)) (t : Touch A m (m+d)) :
    Uniform B A m := by
  intro Y X f b c h
  have v := a.rebased c b h
  have l := t.map c.injects
  have g := b.same_tail c h s (by omega)
  rw [add_on b.linear (Nat.le_refl _)] at l g
  exact le_of_eq (Table.duplicate v g l)

theorem suffix (a : Ins S A m d) (b : Ins S B m e)
    (u : Uniform (A.take (m+d)) (B.take (m+e)) m) : Uniform A B m := by
  intro X Y f x y h
  obtain ⟨Z,z,t⟩ := x.change a.size a.same.symm
  have ax := a.rebased z x t.symm
  have by' := b.rebased z y (t.trans h).symm
  exact context (r:=0) ax by' ax.size (u.change
    (x.keep_cut d (by have := a.size; rw [a.width]; omega))
    (y.keep_cut e (by have := b.size; rw [b.width]; omega)))

end Uniform

theorem Rebase.reserve (h : Rebase A B f m) (l : m < A.n) (a : Goes X A)
    (c : Rebase X Y f m) (s : Same Y B (f m)) :
    ∃ D, Goes D B ∧ Uniform Y D (f m) := by
  obtain ⟨D,F,t,p,u,v⟩ := h.sync l a
  have z := t.start (h.inside l)
  have j := c.lift_embedding p u v z.1 (s.trans z.2.symm)
  refine ⟨D,t,Uniform.fixed j c.before ?_ ?_⟩
  · intro i l'
    exact if_pos l'
  · intro i l' w
    rw [show Rebase.lifted f F m i = F (m+(i-f m)) from if_neg (Nat.not_lt.mpr l')]
    exact v _ (Nat.le_add_right m _) (c.below ((c.linear.back l').trans_lt w))

end Table

end OmegaY.Normalization.Scale
