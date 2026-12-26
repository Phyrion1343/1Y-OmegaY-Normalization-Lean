import ConcatCode

/-! # Copying through a prefix across which there are no parent links -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000

open RootIndexed RootGeometry

namespace Table.Ins
variable {A B X Y : Table} {x y z j d n K L r u : Nat}

/-- No hypothesis on the height, the number of extracted layers, or
which contours are lifted. The whole lowered initial seam is transported. -/
theorem prefix_tiles (h : Ins A B 0 d)
    (p : Peak A x K r y) (a : Tiles p.down X y x n)
    (q : Peak B j L u z) (b : Tiles q.down Y z j n)
    (e : j = x+d) :
    border j z n = border x y n+d ∧
    Packed X Y (Stretch.shift 0 d) (border x y n+1) := by
  let f := Stretch.shift 0 d
  have lin : f.Linear y := (Stretch.linear_shift 0 d).sub (Nat.zero_le _)
  have fe (i : Nat) : f i = i+d := push_right _ (Nat.zero_le _)
  have v : Peak B (f x) K (f r) (f y) := h.rebase.peak (Nat.zero_le _) p
  have w := (h.down (Nat.zero_le _) p).rebase.packed
  rw [p.down_n,peak_down_eq (h.peak (Nat.zero_le _) p) v (fe x).symm] at w
  rw [← fe] at e
  subst j
  obtain ⟨rfl,rfl,rfl⟩ := v.unique q
  exact ⟨(linear_border lin p.left n).symm.trans (fe _),a.exact p v lin w b⟩

/-- If the column at the cut is untouched, the interval condition
forbids every new crossing, even in the last copy. -/
theorem prefix_free (h : Ins A B 0 d) (o : Ordered Y) (a : Same Y B (d+1)) :
    Free Y 0 d := by
  intro k q i j l hi hj hit
  rw [zero_add] at hi hj
  obtain ⟨_,_,b⟩ := (o.interval (touch hit) hi hj).change a.symm (Nat.lt_succ_self _)
  exact h.free l (by omega) (by omega) b

end Table.Ins

variable {s t v : Expr} {d n : Nat}

theorem expanded_same (s : Expr) (n : Nat) :
    Same (code (expand s n)) (code (expand s (n+1))) (length (expand s n)) := by
  have e : (expand s (n+1)).take (length (expand s n)) = expand s n :=
    Expr.ext (expandValues_nested_take _ _ (Nat.le_succ _))
  have a := code_take (expand s (n+1)) (length (expand s n))
  rw [e] at a
  exact a.symm ▸ take_same _ _

theorem concat_expansion_step (t : Expr) (ht : 0 < length t) (n : Nat) :
    Goes (code (expand t n)) (code t) :=
  step_table (step_iff_nonempty.mpr ⟨List.length_pos_iff.mp ht,n,rfl⟩)

end OneY.Normalization
