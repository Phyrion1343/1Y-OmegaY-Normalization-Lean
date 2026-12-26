import ScaleFilled

/-!
The first discrepancy is bounded by the images of two consecutive columns of the shorter word.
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
/-- The first failure is measured on the moved copy of the original
column. The movement acts on the whole prefix through f−1. -/
structure Mismatch (p : Peak G m K a) (X Z : Table) (x n : Nat) : Prop where
  first : a < x
  last : x ≤ m
  width : X.n = x+(n+1)*(m-a)+1
  origin : G.n = m+1
  tiles : Tiles p.down Z a m (n+1)
  prior : Same Z X (x+(n+1)*(m-a))
  lost : Short Z (x+(n+1)*(m-a)) X (x+(n+1)*(m-a)) (x+(n+1)*(m-a))
  ordered : Ordered X
  long : x+(n+1)*(m-a) < Z.n

namespace Mismatch
variable {p : Peak G m K a}
local notation "L" => ((n+1)*(m-a))

theorem offset (_h : Mismatch p X Z x n) : 0 < L :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt p.left)

theorem border_eq (_h : Mismatch p X Z x n) : a+L = border m a n := (border_succ p.left n).symm

theorem front (h : Mismatch p X Z x n) : Same X p.down (m+1) := by
  have w := border_ge m a n
  have := h.first
  have := h.border_eq
  exact (h.prior.symm.restrict (by omega)).trans h.tiles.start

theorem repeated (h : Mismatch p X Z x n) : Slide X Z a L (x+1) :=
  ((h.tiles.block (n+1) (Nat.le_refl _)).restrict (Nat.succ_le_succ h.last)).source (h.front.restrict (Nat.succ_le_succ h.last))

theorem self (h : Mismatch p X Z x n) : Slide X X a L x := by
  apply Span.target (h.repeated.restrict (Nat.le_succ _)) h.prior
  intro i g
  have l := pushMono a L g
  rw [push_right (Nat.le_of_lt h.first)] at l
  exact l

theorem filled (h : Mismatch p X Z x n) : Filled X a L :=
  (h.tiles.filled (Nat.le_succ _) h.border_eq).same
    (h.prior.symm.restrict (Nat.add_lt_add_right h.first _))

theorem projection (h : Mismatch p X Z x n) :
    ∃ F K' y, ∃ u : Peak F x K' y, ∃ D Y,
      Ordered F ∧ Same F X x ∧ Short X x F x x ∧
      Slice u X D Y a L ∧ D.n = x+L+1 ∧ Y.n = x+L+1 := by
  obtain ⟨B,v⟩ := move_last h.self h.first
  have s := slide_same v.slide h.repeated h.first.le
    ((v.pre.trans h.prior.symm).restrict (Nat.add_lt_add_right h.first _))
  exact project_exists h.self h.first h.offset h.ordered h.width h.filled v (s.symm.short h.lost)

end Mismatch

def Local (X G : Table) (x : Nat) :=
  ∃ W L y, Rise X W x L y ∧ Comes G W

theorem Local.reach (h : Local X G x) (s : Same F X x) (b : Short X x F x x)
    (o : Ordered F) (w : F.n = x+1) : Comes G F := by
  obtain ⟨W,_,_,u,c⟩ := h
  exact c.trans (u.below s b o w)

theorem Rise.mismatch (p : Rise A G m K a) (o : Ordered A)
    (h : Excess A a m (x+(n+1)*(m-a))) (l : a < x) (w : x ≤ m) :
    ∃ Z, Mismatch p.peak (A.take (x+(n+1)*(m-a)+1)) Z x n := by
  have left := h.left
  have u := h.bound_end
  have last := h.start
  obtain ⟨Z,v,z⟩ := p.peak.build (n+1)
  have t := v.period left (Nat.succ_pos 0) (Nat.le_refl (n+1))
  rw [Nat.one_mul] at t
  have b : x+(n+1)*(m-a)-(m-a)+1 ≤ border m a n+1 := by
    rw [Nat.succ_mul];unfold border;omega
  obtain ⟨pre,s⟩ := h.stream (t.restrict b) (v.start.trans p.same)
  refine ⟨Z,l,w,Nat.min_eq_left u,p.width,v,pre.trans ((take_same _ _).symm.restrict
    (Nat.le_succ _)),Short.change_right s (take_same _ _),o.take _,?_⟩
  rw [z];unfold border;omega

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Mismatch.projection
