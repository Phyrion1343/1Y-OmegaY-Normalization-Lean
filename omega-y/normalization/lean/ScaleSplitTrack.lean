import ScaleSplitCapacity

/-!
Exact contraction along shifted columns of a division.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
namespace Division
variable (v' : Division A B a H x)
include v'
local notation "μ" => push a 1
local notation "π" => pull a 1

theorem tracks (l : a ≤ i) (u : i < x) :
    Tracks A B o (o ∘ π) (μ) i (i+1) q := by
  have m (j : ℕ) : (o ∘ π) (μ j) = o j := by rw [Function.comp_apply,pull_push]
  refine ⟨(m q).symm,?_,?_⟩
  · intro v r e g
    rw [← push_right l] at e
    have t : Contains A (π r) i := by
      by_cases z : r = a
      · subst r
        rw [pull_pre le_rfl]
        have b : Contains B (a+1) (μ i) := by
          rw [push_right l]
          rcases l.eq_or_lt with rfl|f
          · exact .inl rfl
          exact .inr (v'.path f u.le)
        apply (v'.slide.path' u).mp
        rw [push_at];exact b
      exact (v'.slide.path' u).mp (by
        rcases lt_or_gt_of_ne z with z|z
        · rw [pull_left z,push_left z];exact e
        rw [push_pull z];exact e)
    rw [m]
    exact v t (lt_of_not_ge fun y => (not_lt_of_ge (pull_le_iff.mp y)) g)
  intro v r e g
  have b := (v'.slide.path' u).mpr e
  rw [push_right l] at b
  rw [← m,← m r]
  exact v b (push_less.mpr g)

theorem exact_price (l : a ≤ i) (u : i < x) :
    price B (o ∘ π) (i+1) (k.map (μ)) = price A o i k := by
  have z : k.On (Tracks A B o (o ∘ π) (μ) i (i+1)) := by
    induction k with
    | sky => trivial
    | tip P j d ih => exact ⟨ih,v'.tracks l u⟩
  unfold price
  rw [collapse_map z]

theorem lost_first (l : a ≤ i) (u : i ≤ x) : ¬Kept B (o ∘ π) (i+1) a := by
  have b : Contains B (a+1) (i+1) := by
    rcases l.eq_or_lt with rfl|f
    · exact .inl rfl
    exact .inr (v'.path f u)
  intro h
  apply h b (Nat.lt_succ_self _)
  rw [Function.comp_apply,Function.comp_apply,pull_pre le_rfl,pull_succ le_rfl]

theorem clone_fee (w : Ordered A) (q : Static A a H) (r : Admissible a H) :
    fee B (o ∘ π) (a+1) = price A o a H := by
  have g := v'.mark w q r
  rw [g.bill (show (o ∘ π) a = (o ∘ π) (a+1) by
    simp only [Function.comp_apply,pull_succ (Nat.le_refl _),pull_pre (Nat.le_refl _)])]
  exact v'.same.pre_price (Nat.lt_succ_self _) (fun j b => by
    rw [Function.comp_apply,pull_pre b]) ((v'.same.loc (Nat.lt_succ_self _)).mp (loc v'.link))

end Division

end Table

end OmegaY.Normalization.Scale
