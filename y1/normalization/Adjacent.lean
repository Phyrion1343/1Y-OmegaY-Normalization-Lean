import Code
import OneY.PseudoSelection

/-! # Arbitrarily high links between two consecutive columns -/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {j B u k : Nat} {s : Expr}

theorem adjacent_selection (F : ParentForest) (v : Nat → Nat) (h : F.parent (j+1) = some j)
    (p : 0 < v j) (l : v j < v (j+1)) : (select F v).forest.parent (j+1) = some j := by
  refine (restrictedParent_some_iff _ _ _ _).mpr
    ⟨ParentForest.ancestor_to_zeroY (.direct h),p,l,?_⟩
  intro q g _ _
  exact Nat.le_of_lt_succ (ZeroY.Forest.ancestor_lt F.parent_left g)

/-- A final column starting more than B² above the required level
selects j on every row of j, spending at most B² before extraction. -/
theorem adjacent_layer (a : RootedRow) (pj : a.row.forest.parent (j+1) = some j)
    (bj : a.row.value j ≤ B) (h : u+B*B < a.row.value (j+1)) :
    let M := mountain a.row a.positive
    (M.row (M.height j)).parent (j+1) = some j ∧
    u < a.extract.row.value (j+1) ∧ M.topForest.parent (j+1) = some j := by
  let M := mountain a.row a.positive
  have hb : M.height j < B := Nat.lt_of_lt_of_le (height_lt a.row (a.positive j)) bj
  have all : ∀ r, r ≤ M.height j →
      (M.row r).parent (j+1) = some j ∧
      a.row.value (j+1) ≤ (rows a.row r).value (j+1)+r*B := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨pj,by simp [rows]⟩
    | succ r ih =>
      intro w
      obtain ⟨z,l⟩ := ih (by omega)
      change (rows a.row r).forest.parent (j+1) = some j at z
      have v : (rows a.row r).value j ≤ B :=
        Nat.le_trans (rows_value_antitone a.row (Nat.zero_le r) _) bj
      have r' : a.row.value (j+1) ≤ (rows a.row (r+1)).value (j+1)+(r+1)*B := by
        rw [rows,Row.next_value,Row.difference,z,Nat.succ_mul]
        simp only
        omega
      refine ⟨adjacent_selection (rows a.row r).forest (rows a.row r).difference z
        ((live_iff_le_height _ (a.positive j) _).mpr w) ?_,r'⟩
      have v' : (rows a.row (r+1)).value j ≤ B :=
        Nat.le_trans (rows_value_le _ _ _) v
      have z' := Nat.mul_le_mul_right B (by omega : r+1+1 ≤ B)
      rw [Nat.succ_mul] at z'
      change (rows a.row (r+1)).value j < (rows a.row (r+1)).value (j+1)
      omega
  obtain ⟨t,d⟩ := all (M.height j) (Nat.le_refl _)
  have h' := M.parent_source t
  have g := (M.rootAt_of_parent t).trans (M.top_root j)
  have eq : M.height (j+1) = M.height j + 1 := by
    by_cases v : M.height j + 1 < M.height (j+1)
    · have b := M.rootAt_strict_mono (Nat.lt_succ_self _) (Nat.le_of_lt v)
      have e := M.rootAt_lt v
      rw [g] at b
      exact False.elim (Nat.not_lt.mpr (Nat.le_of_lt_succ e) b)
    omega
  refine ⟨t,?_,(M.topForest_parent_some_iff _ _).mpr ⟨by omega,by rw [eq];exact g⟩⟩
  change u < (rows a.row (M.height (j+1))).value (j+1)
  change (rows a.row (M.height j)).forest.parent (j+1) = some j at t
  have v : (rows a.row (M.height j)).value j ≤ B :=
    Nat.le_trans (rows_value_antitone a.row (Nat.zero_le _) _) bj
  have z' := Nat.mul_le_mul_right B hb
  rw [Nat.succ_mul] at z'
  rw [eq,rows,Row.next_value,Row.difference,t]
  simp only
  omega

theorem adjacent_next (a : RootedRow) (pj : a.row.forest.parent (j+1) = some j)
    (bj : a.row.value j ≤ B) (h : u+B*B < a.row.value (j+1)) (v : B ≤ u) :
    a.extract.row.forest.parent (j+1) = some j ∧ u < a.extract.row.value (j+1) := by
  obtain ⟨_,h',t⟩ := adjacent_layer a pj bj h
  refine ⟨?_,h'⟩
  change (rawExtract a.row a.positive).forest.parent (j+1) = some j
  rw [rawExtract_parent_eq_topForest]
  exact adjacent_selection _ _ t (topValue_pos _ (a.positive j))
    (Nat.lt_of_le_of_lt (Nat.le_trans (topValue_le a.row j) (Nat.le_trans bj v)) h')

theorem adjacent_layers (a : RootedRow) (pj : a.row.forest.parent (j+1) = some j)
    (bj : a.row.value j ≤ B) (h : B+k*(B*B) < a.row.value (j+1)) :
    (layers a k).row.forest.parent (j+1) = some j := by
  induction k generalizing a with
  | zero => exact pj
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at h
    obtain ⟨v,w⟩ := adjacent_next a pj bj h (Nat.le_add_right _ _)
    have e : layers a (k+1) = layers a.extract k := by
      clear h ih w
      induction k with
      | zero => rfl
      | succ k ih' => exact congrArg RootedRow.extract ih'
    rw [e]
    exact ih a.extract v (Nat.le_trans (topValue_le _ _) bj) w

theorem adjacent_high (w : j+1 < length s)
    (bj : (base s).row.value j ≤ B) (h : B+(k+1)*(B*B) < (base s).row.value (j+1)) :
    code s k j j (j+1) := by
  have p : (base s).row.forest.parent (j+1) = some j :=
    adjacent_selection linearForest _ rfl ((base s).positive j)
      (Nat.lt_of_le_of_lt (Nat.le_trans bj (Nat.le_add_right _ _)) h)
  have t : ((graph s (k+1)).row 0).parent (j+1) = some j := adjacent_layers (base s) p bj h
  exact Table.layer ((code_iff w).mpr ⟨0,.direct t,rfl⟩) (Nat.lt_succ_self k)

end OneY.Normalization
