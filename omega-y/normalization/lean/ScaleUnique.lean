import ScaleAdjoin

/-!
Determinacy and prefix nesting of block copies.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
theorem Slide.early (v : A.Slide B a d n) (l : j < n) (e : i < a) :
    B h i (μ j) ↔ A h i j := by
  have q := v.base (h:=h) (i:=i) l
  rw [push_left e] at q
  constructor <;> intro y
  · rw [map_left (valid y) ((size y).trans e)] at q; exact q.mp y
  rw [map_left (valid y) ((size y).trans e)] at q
  exact q.mpr y

theorem Slide.late (v : A.Slide B a d n) (l : j < n) (e : a ≤ j) (t : i < a) :
    B h i (j+d) ↔ A h i j := by
  rw [← push_right e]
  exact v.early l t

theorem Slide.exact (v : A.Slide B a d n) (l : j < n) (e : a < j) :
    col B (j+d) = spread B (μ) (col A j) := by
  apply column_eq
  intro g i
  rw [← push_right e.le]
  rcases lt_or_ge i (μ j) with y|y
  · obtain ⟨k,r,o⟩ := Span.push_range e y
    exact v.image l r o
  exact iff_of_false (fun b => y.not_gt (lt b))
    (fun b => y.not_gt (((v.restrict l.le).spread_shape (A.fits j) b).2))

theorem slide_same (v : A.Slide B a d (x+1)) (w : A.Slide C a d (x+1))
    (l : a ≤ x) (s : Same B C (a+d+1)) : Same B C (x+d+1) := by
  induction x, l using Nat.le_induction with
  | base => exact s
  | succ n an ih =>
    have e := ih (v.restrict (Nat.le_succ _)) (w.restrict (Nat.le_succ _))
    have k : a < n+1 := Nat.lt_succ_of_le an
    have q : Same B C (n+1+d) := by rw [Nat.add_right_comm]; exact e
    apply q.column
    rw [v.exact (Nat.lt_succ_self _) k,w.exact (Nat.lt_succ_self _) k]
    intro h t l
    rw [← push_right k.le] at l
    obtain ⟨i,r,y⟩ := Span.push_range k l
    exact spread_congr q (by rw [← push_right k.le]; exact v.strict r) y

variable {y : ℕ}

theorem border_succ (l : y < x) (b : Nat) : border x y b = y+(b+1)*(x-y) := by
  unfold border; rw [Nat.succ_mul]; omega

theorem border_mono (x y : Nat) (l : m ≤ n) : border x y m ≤ border x y n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _

theorem border_strict (yx : y < x) (l : m < n) : border x y m < border x y n :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right l (by omega : 0 < x-y)) _

theorem border_ge (x y n : Nat) : x ≤ border x y n := Nat.le_add_right _ _


theorem Tiles.agree (h : A.Tiles B a x n) (g : A.Tiles C a x n) (l : a < x) :
    Same B C (border x a n+1) := by
  induction n with
  | zero =>
    simp only [border,Nat.zero_mul,Nat.add_zero]
    exact h.start.trans g.start.symm
  | succ n ih =>
    have t := ih (h.lower n (Nat.le_succ _)) (g.lower n (Nat.le_succ _))
    rw [border_succ l] at t
    exact slide_same (h.block _ le_rfl) (g.block _ le_rfl) l.le t

theorem Tiles.past (h : A.Tiles B a x n) (l : a < x) (t : i < a) :
    B g i (border x a n) ↔ A g i x :=
  (h.block n le_rfl).late (Nat.lt_succ_self x) l.le t

end Table

end OmegaY.Normalization.Scale
