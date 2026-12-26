import Tail
import OneY.ExpansionCompute

/-! # Small certificates on the original expansion

The full search for the bad cell and the extra all-one layers can be
avoided when evaluating concrete examples in the kernel.
-/
namespace OneY.Normalization
open OneY.Numeric OneY.RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A compressed D step, without having to find the active layer by evaluation. -/
theorem decrement (s t : Expr) (P : List Nat) (v : Nat) (hv : 0 < v)
    (hs : s.values = P ++ [v+1]) (ht : t.values = P ++ [v]) :
    ExpansionPath s t := by
  have len : s.values.length-1 = P.length := by simp [hs]
  have last : s.values[s.values.length-1]?.getD 1 = v+1 := by rw [len,hs]; simp
  have ne : findBadRoot s.values s.legal (s.values.length-1) ≠ none := by
    intro hn
    have e := ofSequence_rootsOne s.values s.legal _
      ((findBadRoot_none_iff _ _ _).mp hn)
    change s.values[s.values.length-1]?.getD 1 = 1 at e
    omega
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp ne
  have acc := expandValues_first_seam_succ s.values s.legal 1 hz (by decide)
  rw [last,len] at acc
  have bad := (findBadRoot_sound s.values s.legal _ hz).2
  have hy : z.column < s.values.length-1 :=
    (rows (layers (rootedSequence s.values s.legal) z.layer).row z.row).forest.parent_left bad.1
  have wid : P.length < (expand s 1).values.length := by
    change P.length < (expandValues _ _ _).length
    rw [expandValues_of_badRoot _ _ _ hz, reconstructedValues_length,Nat.one_mul]
    omega
  have val : (expand s 1).values[P.length] = v := by
    change (expand s 1).values[P.length]?.getD 1 + 1 = v + 1 at acc
    simpa only [List.getElem?_eq_getElem wid, Option.getD_some, Nat.add_right_cancel_iff] using acc
  have eq : (expand s 1).take (P.length+1) = t := by
    apply Expr.ext
    change (expand s 1).values.take _ = t.values
    rw [ht,List.take_succ_eq_append_getElem wid,val]
    have h : (expand s 1).values.take (s.values.length-1) =
        s.values.take (s.values.length-1) := expandValues_take s.values s.legal 1
    rw [len,hs] at h
    simp [h]
  rw [← eq]
  exact (ExpansionPath.single s 1).trans (path_take _ _)

/-- A witness for the last difference-one edge identifies the unique answer. -/
theorem root_of_bad (s : Expr) (z : RootAddress)
    (h : BadAt (rootedSequence s.values s.legal) z.layer z.row (s.values.length-1) z.column) :
    findBadRoot s.values s.legal (s.values.length-1) = some z := by
  cases e : findBadRoot s.values s.legal (s.values.length-1) with
  | none =>
    have eq := ofSequence_rootsOne _ s.legal _ ((findBadRoot_none_iff _ _ _).mp e)
    have gt := badAt_value_gt_one h
    have le := layers_value_antitone (rootedSequence s.values s.legal) (Nat.zero_le z.layer)
      (s.values.length-1)
    change _ ≤ (ofSequence s.values).value (s.values.length-1) at le
    omega
  | some w => exact congrArg some (rootAddress_unique (findBadRoot_sound _ _ _ e).2 h)

/-- Above the active layer all columns are ordinary copies of the part
strictly preceding the old last column. -/
theorem empty_above (a : RootedRow) {K d x y J k : Nat}
    (h : BadAt a K d x y) (hk : K < k) (hj : J ≤ k)
    (ones : ∀ c, c < x → (layers a J).row.value c = 1) (c : Nat) :
    (expandedMountain a h k).height c = 0 := by
  rw [expandedMountain_above _ h hk]
  let C := ordinaryCopyContext (layers a k).row (layers a k).positive
    (badAtTerminalContext a h).coordinates
  have h1 := ones (C.source0 c) (C.source0_bounds c)
  have hle := layers_value_antitone a hj (C.source0 c)
  have hp := (layers a k).positive (C.source0 c)
  have hn := (layers a k).row.parent_none_of_one
    (show (layers a k).row.value (C.source0 c) = 1 by omega)
  exact Nat.eq_zero_of_le_zero ((C.mountain.parent_none_iff 0 (C.source0 c)).mp hn)

private theorem extend_top (l r : List RowMountain) (top : Nat → Nat)
    (h : ∀ M ∈ r, ∀ c, M.height c = 0) :
    TowerReconstruction.assemble (l++r) top = TowerReconstruction.assemble l top := by
  have e : TowerReconstruction.assemble r top = top := by
    induction r with
    | nil => rfl
    | cons m r ih =>
      rw [TowerReconstruction.assemble, ih (by intro M hm; exact h M (List.mem_cons_of_mem _ hm))]
      funext c
      have g := Reconstruction.value_top m top c
      rw [h m List.mem_cons_self c] at g
      exact g
  induction l with
  | nil => exact e
  | cons a l ih => rw [List.cons_append,TowerReconstruction.assemble,TowerReconstruction.assemble,ih]

def shortExpansion (s : Expr) (z : RootAddress)
    (h : BadAt (rootedSequence s.values s.legal) z.layer z.row (s.values.length-1) z.column)
    (J n : Nat) :=
  reconstructedValuesCompute (expandedGraphs _ h J)
    (s.values.length-1+n*(s.values.length-1-z.column))

theorem shortExpansion_eq (s : Expr) (z : RootAddress)
    (h : BadAt (rootedSequence s.values s.legal) z.layer z.row (s.values.length-1) z.column)
    (J n : Nat) (hk : z.layer < J) (hj : J ≤ sequenceBound s.values)
    (ones : ∀ c, c < s.values.length-1 →
      (layers (rootedSequence s.values s.legal) J).row.value c = 1) :
    (expand s n).values = shortExpansion s z h J n := by
  change expandValues s.values s.legal n = _
  rw [expandValues_of_badRoot _ _ _ (root_of_bad s z h)]
  unfold shortExpansion
  rw [← reconstructedValues_eq_compute]
  change reconstructedValues (expandedGraphs _ h (sequenceBound s.values)) _ = _
  let tail := (List.range' J (sequenceBound s.values-J)).map (expandedMountain _ h)
  have e : expandedGraphs _ h (sequenceBound s.values) = expandedGraphs _ h J ++ tail := by
    simp only [expandedGraphs, tail, List.range_eq_range', ← List.map_append]
    have a : List.range' 0 J ++ List.range' (0+1*J) (sequenceBound s.values-J) =
        List.range' 0 (J+(sequenceBound s.values-J)) := List.range'_append
    rw [Nat.one_mul, Nat.zero_add, Nat.add_sub_of_le hj] at a
    rw [a]
  have heights : ∀ M ∈ tail, ∀ c, M.height c = 0 := by
    intro M hm c
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hm
    obtain ⟨u,_,he⟩ := List.mem_range'.mp hk'
    have le : J ≤ k := by omega
    exact empty_above _ h (by omega) le ones c
  unfold reconstructedValues
  rw [e,extend_top _ _ _ heights]

end OneY.Normalization
