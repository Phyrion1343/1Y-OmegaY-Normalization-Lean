import cli.RouteCopy

/-! # An independent compressed evaluator for lifted 1-Y expansions -/
namespace OneY.Normalization.Machine
open Table Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {A Z : Table} {M : Mat} {m x t a b k n K r : Nat} {s : Expr} {z : RootAddress}

structure Snapshot where
  root : Nat
  width : Nat
  digits : List Nat

/-- Record the zero-based bad root, total width, and a requested prefix.
An empty result means that the last column had no parent. -/
def snapshot (s : Expr) (n t : Nat) : Option Snapshot :=
  let M := (inputFast s).cols
  let m := length s-1
  if top (M m) m = ⊥ then none else
    let a := peak (M m) m
    let w := border m a n
    let b := min t w
    some ⟨a,w,decodeFast (copyPart M m a b) b⟩

theorem snapshot_eq (s : Expr) (n t : Nat) :
    snapshot s n t =
      (findBadRoot s.values s.legal (length s-1)).map fun z =>
        ⟨z.column,length (expand s n),(expand s n).values.take t⟩ := by
  have u := (input_ok s).shows
  rw [code_n] at u
  simp only [snapshot,inputFast_eq]
  cases h : findBadRoot s.values s.legal (length s-1) with
  | none =>
    have b : top ((input s).cols (length s-1)) (length s-1) = ⊥ := by
      by_cases e : length s = 0
      · rw [e];rfl
      exact (u (by omega : length s-1 < length s)).blank.mpr (blank_of_none h)
    rw [if_pos b]
    rfl
  | some z =>
    have g : Bad s z := h
    have c := u (by have := g.nonempty;omega : length s-1 < length s)
    have f : top ((input s).cols (length s-1)) (length s-1) ≠ ⊥ :=
      fun e => (c.blank.mp e) g.peak.bit
    rw [if_neg f,c.peak_eq g.peak,part_values g u (Nat.min_le_right _ _),← Bad.size g]
    have v : (expand s n).values.take (min t (length (expand s n))) =
        (expand s n).values.take t := by
      rw [← List.take_take,List.take_length]
    simp only [Option.map_some,v]

def expandPrefix (s : Expr) (n t : Nat) : List Nat :=
  match snapshot s n t with
  | none => (s.values.take (length s-1)).take t
  | some v => v.digits

theorem expandPrefix_eq (s : Expr) (n t : Nat) :
    expandPrefix s n t = (expand s n).values.take t := by
  rw [expandPrefix,snapshot_eq]
  cases h : findBadRoot s.values s.legal (length s-1) with
  | some z => rfl
  | none =>
    have v := expandValues_of_no_parent s.values s.legal n ((findBadRoot_none_iff _ _ _).mp h)
    change (s.values.take (length s-1)).take t = (expandValues s.values s.legal n).take t
    rw [v]

/-- The displayed upper bound avoids enumerating the rows to obtain
the exact width. The evaluator materializes only the actual output. -/
def expandFast (s : Expr) (n : Nat) : List Nat :=
  expandPrefix s n ((n+1)*length s)

theorem expandFast_eq (s : Expr) (n : Nat) : expandFast s n = (expand s n).values := by
  rw [expandFast,expandPrefix_eq]
  apply List.take_of_length_le
  change length (expand s n) ≤ (n+1)*length s
  rw [Nat.succ_mul,Nat.add_comm]
  cases h : findBadRoot s.values s.legal (length s-1) with
  | some z =>
    rw [Bad.size h]
    exact Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (by omega))
  | none =>
    change (expandValues s.values s.legal n).length ≤ _
    rw [expandValues_of_no_parent _ _ _ ((findBadRoot_none_iff _ _ _).mp h),List.length_take]
    unfold length;omega

end OneY.Normalization.Machine
