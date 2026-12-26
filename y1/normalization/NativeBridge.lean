import Code
import Tiles
import OneY.Dynamics

/-!
# Exact correspondence of one-step relations

This file connects the independently defined row-root table rule to
OneY.Numeric.expand. Both directions hold with no numeral, layer or
copy-count restrictions.
-/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Bad
variable {s : Expr} {z : RootAddress}

theorem size (h : Bad s z) (n : Nat) :
    length (expand s n) = Table.border (length s-1) z.column n := h.width n

theorem tiles (h : Bad s z) (n : Nat) :
    Table.Tiles (Bad.peak h).down (code (expand s (n+1))) z.column (length s-1) n := by
  let x := length s-1
  let y := z.column
  have l : y < x := h.left
  have max' : ∀ {b}, b ≤ n → Table.border x y b < length (expand s (n+1)) := by
    intro b t
    rw [h.size]
    exact Table.border_strict l (Nat.lt_succ_of_le t)
  constructor
  · intro k q i j g
    have le : j ≤ x := Nat.le_of_lt_succ g
    exact (h.output_iff (Nat.lt_of_le_of_lt (Nat.le_trans le (Table.border_ge _ _ _))
      (max' (Nat.le_refl _)))).trans (h.down_iff le).symm
  · intro b hb
    let t := b*(x-y)
    have w : x+t < length (expand s (n+1)) := max' hb
    have end' : ∀ {j}, j < x+1 → push y t j < length (expand s (n+1)) := by
      intro j hj
      unfold push
      split <;> omega
    have anchor : y+t < length (expand s (n+1)) := by omega
    have work (k : Nat) : Band (h.copies k) (h.copies k) y t x := actual_band (Bad.edge h) k b
    apply Table.slide_of_fields
    · intro k q i j hj
      rw [h.output_iff (end' hj),h.down_iff (Nat.le_of_lt_succ hj)]
      exact (work k).image (Nat.le_of_lt_succ hj)
    · intro k q i j hj j' s' e
      rw [h.output_iff (end' hj),h.output_iff anchor,h.down_iff (Nat.le_of_lt_succ hj)]
      exact (work k).middle s' e j' (Nat.le_of_lt_succ hj)
    · intro k q i j hj j' _ a e
      rw [h.output_iff (end' hj),h.output_iff anchor,h.down_iff (Nat.le_of_lt_succ hj)]
      exact (work k).extra_row a e j' (Nat.le_of_lt_succ hj)

theorem cover_steps (h : Bad s z) (n : Nat) :
    Table.Goes (code (expand s n)) (code s) := by
  have l := h.left
  have step := h.tiles n
  have le := Table.border_strict l (Nat.lt_succ_self n)
  have width : (code s).n = length s-1+1 := by rw [code_n]; omega
  have w : Table.border (length s-1) z.column n ≤ (code (expand s (n+1))).n := by
    rw [code_n,h.size]; exact Nat.le_of_lt le
  have eq : (expand s (n+1)).take (length (expand s n)) = expand s n :=
    Expr.ext (expandValues_nested_take _ _ (Nat.le_succ _))
  have e := Table.Goes.copy width (Bad.peak h) step w
  rwa [← h.size,← code_take,eq] at e

end Bad

variable {s t : Expr}

theorem step_table (h : Step t s) : Table.Goes (code t) (code s) := by
  obtain ⟨ne,n,rfl⟩ := step_iff_nonempty.mp h
  cases hz : findBadRoot s.values s.legal (length s-1) with
  | some z => exact Bad.cover_steps hz n
  | none =>
    have w : 0 < length s := List.length_pos_iff.mpr ne
    have e : expand s n = s.take (length s-1) :=
      Expr.ext (expandValues_of_no_parent _ _ _ ((findBadRoot_none_iff _ _ _).mp hz))
    rw [e,code_take]
    exact .pop (by rw [code_n]; omega) (blank_of_none hz)

theorem table_step {B : Table} (h : Table.Goes B (code s)) :
    ∃ t, Step t s ∧ B = code t := by
  cases h with
  | @pop _ x w b =>
    rw [code_n] at w
    have e : x = length s-1 := by omega
    have ne : s.values ≠ [] := List.length_pos_iff.mp (show 0 < length s by omega)
    refine ⟨expand s 0,step_iff_nonempty.mpr ⟨ne,0,rfl⟩,?_⟩
    have eq : expand s 0 = s.take (length s-1) := Expr.ext (expandValues_zero _ _)
    rw [eq,e,code_take]
  | @copy _ C x K g y n w p b wide =>
    rw [code_n] at w
    have e : x = length s-1 := by omega
    subst x
    have ne : s.values ≠ [] := List.length_pos_iff.mp (show 0 < length s by omega)
    cases hz : findBadRoot s.values s.legal (length s-1) with
    | none => exact False.elim (blank_of_none hz p.bit)
    | some z =>
      obtain ⟨rfl,rfl,rfl⟩ := p.unique (Bad.peak hz)
      refine ⟨expand s n,step_iff_nonempty.mpr ⟨ne,n,rfl⟩,?_⟩
      have eq := b.agree (Bad.tiles hz n) p.left
      have e : (expand s (n+1)).take (length (expand s n)) = expand s n :=
        Expr.ext (expandValues_nested_take _ _ (Nat.le_succ _))
      have g : (code (expand s (n+1))).take (length (expand s n)) = code (expand s n) := by
        rw [← code_take,e]
      rw [Bad.size hz] at g
      apply Table.take_eq _ wide (Bad.size hz n)
      rw [← g]
      exact (eq.restrict (Nat.le_succ _)).trans (Table.take_same _ _).symm

theorem table_iff {B : Table} : Table.Goes B (code s) ↔ ∃ t, Step t s ∧ B = code t :=
  ⟨table_step,by rintro ⟨t,h,rfl⟩; exact step_table h⟩

end OneY.Normalization

#print axioms OneY.Normalization.table_iff
