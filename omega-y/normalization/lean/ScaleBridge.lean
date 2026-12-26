import ScaleExact

/-!
In a return to the old anchor each long block contains a second copy of its start. Filledness transfers every multi-index crossing bit.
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
theorem Return.anchor (r : Return A a (a+d)) (v : BelowCol A a (a+d)) : Anchor A A a d := by
  refine ⟨Same.refl _ _,r,?_⟩
  intro j e l
  refine ⟨rfl,?_⟩
  rcases e.eq_or_lt with rfl|t
  · exact .inl rfl
  exact .inr (.inr (v.chain l t))

theorem Tiles.bridge (u : Peak X x L y) (t : Tiles u.down C y x n)
    (link : u.down L y (y+d)) (l : b+1 ≤ n)
    (pre : u.down.Return y (y+d)) :
    Slide C C (border x y b) d (border x y b+1) := by
  have dv := lt link
  have yd := bound link
  rw [u.down_n] at yd
  have yv := u.left
  let P := (b+1)*(x-y)
  have j : border x y b = y+P := border_succ yv b
  have z : border x y b+d = push y P (y+d) := by
    rw [j,push_right (Nat.le_add_right y d)];omega
  have B := t.block (b+1) l
  have c := B.carry yd link
  rw [push_at,← j,← z] at c
  suffices Return C (border x y b) (border x y b+d) from (this.anchor ⟨_,c⟩).start
  intro g i a
  unfold col
  rw [z]
  rcases lt_or_ge i y with lo|lo
  · rw [B.early yd lo,t.seam u (Nat.le_of_succ_le l) lo.le,
        u.left_iff lo,← u.down_same yv]
    exact pre lo
  have o := Group.pushPull y P i
  rw [pull_gap lo (a.le.trans_eq j)] at o
  rw [B.member yd dv o,push_at,← j]
  refine ⟨fun p => ⟨.inr p,?_⟩,fun v => v.1.resolve_left (fun e => a.ne e.1)⟩
  have m : Filled C y P := t.filled (Nat.le_of_succ_le l) j.symm
  obtain ⟨g',e,v⟩ := m lo (j ▸ p)
  rw [← j] at e
  have w := (t.seam u (Nat.le_of_succ_le l) le_rfl).mp e
  exact ⟨_,Table.lower link (loc w) (u.edge_iff.mp w).2.le,v⟩

theorem bridge_square (l : Linear f (y+b)) (z : f (y+b) = y+m+d)
    (s : ∀ i, i < y → f i = i) :
    f ∘ push y b = push y m ∘ push y d := by
  funext i
  change f (push y b i) = push y m (push y d i)
  rcases lt_or_ge i y with a|a
  · rw [push_left a,push_left a,push_left a,s _ a]
  rw [push_right a,push_right a,push_right (by omega : y ≤ i+d),
      l (by omega : y+b ≤ i+b),z]; omega

end Table

end OmegaY.Normalization.Scale
