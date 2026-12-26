import ScaleGlue

/-!
Give an embedded controller block the same background as the moved child.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s f' : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
open OneY.CopyCoordinates
open OneY.Normalization (Matched)
theorem tiles_map (p : Peak G x K a) (p' : Peak T (f' x) (K.map f') (f' a))
    (t : Tiles p.down Z a x n) (v : Tiles p'.down Y (f' a) (f' x) n)
    (q : Injects G T f') (wide : border (f' x) (f' a) n < Y.n)
    (r₀ : Rebase X W f (a+1)) (l : Linear f a)
    (dx : a+d < X.n) (s : Route X Z a d (border x a n))
    (pre : ∀ i, i < a+1 → f i = f' i)
    (w : Same W Y (f (a+1))) :
    Pin W Y (f a) d ((n+1)*(f' x-f' a)) := by
  let C : Context := ⟨a,x,p.left⟩
  let D : Context := ⟨f' a,f' x,p'.left⟩
  have m : Matched C D f' := ⟨rfl,rfl,fun h v => q.inc h (v.trans_lt p.bound)⟩
  obtain ⟨j,end',fix,inc,bits⟩ := s
  let H := Matched.image C D f' ∘ j
  have link : H (a+d) = border (f' x) (f' a) n := by unfold H; rw [Function.comp_apply,end']; exact m.width n
  have hi : Injects (X.take (a+d+1)) Y H := by
    refine ⟨?_,fun e v' => m.strict (inc e (Nat.le_of_lt_succ
      (Nat.lt_of_lt_of_le v' (Nat.min_le_left _ _)))),?_⟩
    · intro i e
      rw [take_n,Nat.min_eq_left dx] at e
      apply Nat.lt_of_le_of_lt _ wide
      rw [← link]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|t'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (m.strict (inc t' (Nat.le_refl _)))
    · have b := bands m (q.both_down p p' rfl).maps t v
      intro k i j₀ _ e
      obtain ⟨j',e'⟩ := take_bit.mp e
      unfold H
      rw [← Addr.map_map]
      apply b _ (bits j' e')
      change j j₀ < border x a n+1
      rw [← end']
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j') with rfl|v'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (inc v' (Nat.le_refl _))
  have fa := pre a (Nat.lt_succ_self _)
  refine lift_anchor r₀ l dx hi (by rw [link,fa,border_succ p'.left]) ?_ w ?_
  · intro i e
    unfold H; rw [Function.comp_apply,fix i e]
    exact (pre _ e).trans (m.original (Nat.le_trans (Nat.le_of_lt_succ e)
      (Nat.le_of_lt p.left))).symm
  · rw [l.succ (Nat.le_refl a),fa]
    have := border_ge (f' x) (f' a) n
    have := p'.left; omega

theorem tiles_anchor (p : Peak G x K a) (p' : Peak T (f' x) (K.map f') (f' a))
    (t : Tiles p.down Z a x n) (v : Tiles p'.down Y (f' a) (f' x) n)
    (q : Injects G T f') (wide : border (f' x) (f' a) n < Y.n)
    (r₀ : Rebase X W f (a+1)) (l : Linear f a)
    (dx : a+d < X.n) (dz : a+d = border x a n) (s : Same X Z (a+d+1))
    (pre : ∀ i, i < a+1 → f i = f' i)
    (w : Same W Y (f (a+1))) :
    Pin W Y (f a) d ((n+1)*(f' x-f' a)) :=
  tiles_map p p' t v q wide r₀ l dx (Route.ident dz s) pre w

end Table

end OmegaY.Normalization.Scale
