import LowTiles

/-!
# Native one-step agreement throughout dimension one

No generation or standardness hypothesis is imposed. After comparison
of tables, injectivity of the numerical 1-Y encoding gives literal
equality of the finite output sequences.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
open OneY.Normalization
variable {s : ZeroY.Expr} {x k q y n : Nat}

open Expansion.Dynamics (Expr diagram diagram_build KeyDimension)

theorem positive_step (p : Preparation front last) (pos : 1 < last)
    (d : MountainKeyDimension p.initial 1) (word : s.values = front ++ [last])
    {t : ZeroY.Expr} (l : 0 < n) (out : expand s.values n = .ok t.values) :
    t = OneY.Numeric.expand s n := by
  have r := p.expandDiagram_of_blocks pos l (p.physicalBlock_run pos n)
  have v : valuesOf (p.physicalBlock pos n).pop = .ok t.values := by
    unfold expand at out
    rw [word,r] at out
    exact out
  have build := expandDiagram_reconstruct (build_success_legal p.initial_build) r v
  have dims := expandDiagram_key_dimension p.initial_build d r
  have pre : Shared (p.physicalBlock pos n) (p.physicalBlock pos n).pop
      (Table.border front.length p.root.column n) := by
    intro i hi
    exact PreservesColumns.pop_prefix _ i (by
      rw [Array.size_pop,p.physicalBlock_size,Nat.add_sub_cancel]
      exact hi)
  have wide : Table.border front.length p.root.column n ≤ (board (block_normal p pos n)).n := by
    change _ ≤ (p.physicalBlock pos n).size
    rw [p.physicalBlock_size]
    exact Nat.le_succ _
  have width : (board (build_normal_of_success build)).n =
      Table.border front.length p.root.column n := by
    change (p.physicalBlock pos n).pop.size = _
    rw [Array.size_pop,p.physicalBlock_size,Nat.add_sub_cancel]
    rfl
  apply code_injective
  rw [← numerical (s:=t) build dims,← origin_tiles p pos d word]
  exact (Table.take_eq (shared_board _ _ pre) wide width).symm

theorem trivial_step (x : Expr) (n : Nat)
    (triv : x.val = [] ∨ x.val.getLast? = some 1 ∨ n = 0) :
    (Dynamics.next x n).val = (OneY.Numeric.expand (Bridge.read x) n).values := by
  have h := Except.ok.inj ((Dynamics.next_run x n).symm.trans (expand_delete_of_trivial x.property n triv))
  rw [h]
  change _ = OneY.Numeric.expandValues x.val (Bridge.read x).legal n
  by_cases z : n = 0
  · subst n
    exact (OneY.Numeric.expandValues_zero _ _).symm
  apply (OneY.Numeric.expandValues_of_no_parent _ _ _ _).symm
  apply OneY.Numeric.Row.parent_none_of_one
  change x.val[x.val.length-1]?.getD 1 = 1
  rcases triv with l|r|r
  · simp [l]
  · rw [← List.getLast?_eq_getElem?,r]; rfl
  contradiction

theorem same_step (x : Expr) (k : KeyDimension x 1) : Bridge.SameStep x := by
  intro n
  by_cases h : x.val = [] ∨ x.val.getLast? = some 1 ∨ n = 0
  · exact trivial_step x n h
  push Not at h
  obtain ⟨front,last,e⟩ := (List.eq_nil_or_concat x.val).resolve_left h.1
  rw [List.concat_eq_append] at e
  have pos : 1 < last := by
    have l : 0 < last := by
      have mem : last ∈ x.val := by rw [e]; simp
      rcases x.property with emp | ⟨r,g,t⟩
      · simp [emp] at mem
      rw [g,List.mem_cons] at mem
      exact mem.elim (by rintro rfl; decide) (t _)
    have ne := h.2.1
    simp [e] at ne
    omega
  obtain ⟨p⟩ := prepare_word (show Canonical.Legal (front ++ [last]) from e ▸ x.property) pos
  have d : MountainKeyDimension p.initial 1 := by
    have eq : diagram x = p.initial := Except.ok.inj ((diagram_build x).symm.trans (by
      rw [e]; exact p.initial_build))
    rw [← eq]
    exact k
  exact congrArg ZeroY.Expr.values (positive_step p pos d (s:=Bridge.read x) e
    (t:=Bridge.read (Dynamics.next x n)) (Nat.pos_of_ne_zero h.2.2) (Dynamics.next_run x n))

theorem low_shared (x : Expr) (k : KeyDimension x 1) : Bridge.Shared x :=
  Bridge.shared_of_low same_step k

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.same_step
#print axioms OmegaY.Normalization.Low.low_shared
