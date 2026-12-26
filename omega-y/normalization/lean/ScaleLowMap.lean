import ScaleBridge

/-!
Grouping each short block into the long one. The left edge of the next block has to be moved a second time.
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
theorem low_map (p : Peak A x K y) (u : Peak X (x+d) L y)
    (link : u.down L y (y+d)) (h : Slide p.down u.down y d (x+1))
    (pre : Same p.down u.down (y+1))
    (t : Tiles p.down B y x n) (c : Tiles u.down C y (x+d) n) :
    ∃ f : ℕ → ℕ, Span B C f (border x y n+1) ∧
      f (border x y n) = border (x+d) y n ∧ Linear f (border x y n) ∧
      ∀ i, i < y → f i = i := by
  have yx := p.left
  induction n with
  | zero =>
    have w : border x y 0 = x := by simp [border]
    have v : border (x+d) y 0 = x+d := by simp [border]
    rw [w,v]
    refine ⟨push y d,?_,push_right (Nat.le_of_lt yx),
      (linear_shift _ _).sub (Nat.le_of_lt yx), fun _ a => push_left a⟩
    apply Span.target (h.source t.start) c.start.symm
    intro i l
    unfold push; split <;> omega
  | succ n ih =>
    let z := border x y n
    let v := border (x+d) y n
    let b := (n+1)*(x-y)
    let e := (n+1)*(x+d-y)
    have eq : z = y+b := border_succ yx n
    have eq' : v = y+e := border_succ u.left n
    obtain ⟨g,gp,ge,gl,gs⟩ := ih (t.lower _ (Nat.le_succ n)) (c.lower _ (Nat.le_succ n))
    change g z = v at ge
    change Linear g z at gl
    let f := push v d ∘ g
    have lin : Linear f z := gl.comp (by rw [ge]; exact linear_shift _ _)
    have a : f z = v+d := by change push v d (g z) = _; rw [ge,push_at]
    have s' : ∀ i, i < y → f i = i := by
      intro i l
      change push v d (g i) = _
      rw [gs i l,push_left (by omega : i < v)]
    have sq : f ∘ push y b =
        push y e ∘ push y d :=
      bridge_square (by rw [← eq]; exact lin) (by rw [← eq,← eq']; exact a) s'
    have sl : Slide C C v d (v+1) := by
      apply c.bridge u link le_rfl
      intro g i l
      exact (pre (Nat.lt_succ_self _)).symm.trans
        (h.late (Nat.lt_succ_of_lt yx) le_rfl l).symm
    have prev : Span B C f (z+1) := Span.join gp sl (by
      intro i l
      rw [← ge]
      exact Nat.lt_succ_of_le (gp.strict.monotone (Nat.le_of_lt_succ l)))
    have part := Span.join h (c.block (n+1) (Nat.le_refl _)) (by
      intro i l
      unfold push; split <;> omega)
    rw [← sq] at part
    have full := (t.block (n+1) (Nat.le_refl _)).cancel_tail part
      (linear_shift _ _) (by change Linear f (push y b y);rw [push_at,← eq];exact lin) (Nat.le_of_lt yx)
      (by change Span B C f (push y b y+1); rw [push_at,← eq]; exact prev)
    have b' : border x y (n+1) = x+b := rfl
    have e' : border (x+d) y (n+1) = x+d+e := rfl
    rw [b',e']
    have lz : z ≤ x+b := by omega
    refine ⟨f,?_,?_,lin.sub lz,s'⟩
    · have qe : (push y b) x = x+b := push_right (Nat.le_of_lt yx)
      rwa [qe] at full
    · rw [lin lz,a]; omega

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.low_map
