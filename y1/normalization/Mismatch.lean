import Project
import Period
import Exact

/-! # Periodic seams meet the lifted anchor bound -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {F G X Y Z : Table} {a d x m n i k q K r j : Nat}

theorem Filled.same (h : Filled X a d) (s : Same Y X (a+d+1)) : Filled Y a d :=
  fun ⦃_ _ _⦄ l b => (s (Nat.lt_succ_self _)).mpr (h l ((s (Nat.lt_succ_self _)).mp b))

theorem Peak.roll (p : Peak G m K r a) (l : a ≤ i) (z : p.down k q i m) :
    p.down k (min a q) a m := by
  obtain ⟨b,_⟩ := (p.right_iff l).mp z
  have u := p.right_low l z
  apply (p.right_iff (Nat.le_refl _)).mpr
  rcases Nat.le_total q a with e|e
  · rw [Nat.min_eq_right e]
    exact ⟨p.lower_path b e,by omega⟩
  rw [Nat.min_eq_left e]
  have := p.root_le
  exact ⟨layer p.bit (by omega),by omega⟩

theorem Tiles.filled {p : Peak G m K r a} (t : Tiles p.down Z a m n)
    (h : j ≤ n) (e : a+d = border m a j) : Filled Z a d := by
  intro k q i l b
  rw [e] at b ⊢
  have v := lt b
  have r' := le b
  have u := p.left
  let f := Stretch.shift a (j*(m-a))
  have z : f m = border m a j := push_right _ (Nat.le_of_lt u)
  rw [← z] at b
  have y' := (t.block j h).under b (Nat.lt_succ_self _) (Stretch.shift_thin u _ (lt b))
  have w : a ≤ f.dn i := by
    change a ≤ pull a (j*(m-a)) i
    unfold pull;split <;> omega
  have c := p.roll w y'
  have s : min a (f.dn q) = pull a d q := by
    change min a (pull _ _ q) = _
    unfold pull
    repeat' split
    all_goals omega
  rw [s] at c
  exact (t.seam p h (Nat.le_refl _)).mpr c

/-- The first failure is measured on the moved copy of the original
column. The movement acts on the whole prefix through f−1. -/
structure Mismatch (p : Peak G m K r a) (X Z : Table) (x n : Nat) : Prop where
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
variable {p : Peak G m K r a}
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
  ((h.tiles.block (n+1) (Nat.le_refl _)).restrict (Nat.succ_le_succ h.last)).congr (h.front.symm.restrict (Nat.succ_le_succ h.last))

theorem self (h : Mismatch p X Z x n) : Slide X X a L x := by
  apply Packed.same (h.repeated.restrict (Nat.le_succ _)) h.prior
  intro i g
  have l := push_strict a L g
  rw [push_right _ (Nat.le_of_lt h.first)] at l
  exact l

theorem moved (h : Mismatch p X Z x n) : Moved X X (Z.take (x+L+1)) a L x := by
  have z := h.long
  have t := h.repeated
  refine ⟨t.same (take_same _ _).symm ?_,((take_same _ _).restrict (Nat.le_succ _)).trans h.prior,?_⟩
  · intro i g
    exact Nat.lt_succ_of_le (by
      have l := push_mono a L (Nat.le_of_lt_succ g)
      rwa [push_right _ (Nat.le_of_lt h.first)] at l)
  · rw [take_n];omega

theorem filled (h : Mismatch p X Z x n) : Filled X a L :=
  (h.tiles.filled (Nat.le_succ _) h.border_eq).same
    (h.prior.symm.restrict (Nat.add_lt_add_right h.first _))

theorem projection (h : Mismatch p X Z x n) :
    ∃ F K' r' y, ∃ u : Peak F x K' r' y, ∃ D Y,
      Ordered F ∧ Same F X x ∧ Short X x F x x ∧
      Slice u X D Y a L ∧ D.n = x+L+1 ∧ Y.n = x+L+1 := by
  apply project_exists h.self h.first h.offset h.ordered h.width h.filled h.moved
  obtain ⟨i,k,q,l,v,w,u⟩ := h.lost
  exact ⟨i,k,q,l,v,fun b => w b.2,fun ⦃_ _ _⦄ j y =>
    ((take_same _ _) (Nat.lt_succ_self _)).trans (u j y)⟩
end Mismatch

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Mismatch.projection
