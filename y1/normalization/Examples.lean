import Reduction

/-! # Complete normalization examples for the native 1-Y relation -/
namespace OneY.Normalization.Examples
open OneY.Numeric
open ZeroY (Expr)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private theorem same (x y : Expr) (n m : Nat)
    (h : expandValuesCompute x.values x.legal n = expandValuesCompute y.values y.legal m) :
    expand x n = expand y m := by
  apply Expr.ext
  change expandValues _ _ _ = expandValues _ _ _
  rw [expandValues_eq_compute, expandValues_eq_compute]
  exact h

private theorem step (x y : Expr) (n : Nat)
    (h : expandValuesCompute x.values x.legal n = y.values) : ExpansionPath x y := by
  have e : expand x n = y := by
    apply Expr.ext
    change expandValues _ _ _ = _
    rw [expandValues_eq_compute]
    exact h
  exact e ▸ ExpansionPath.single x n

def w125 : Expr := ⟨[1,2,5],by simp [ZeroY.Legal]⟩
def w13 : Expr := Expr.seed 2

/-- Both words use genuine extraction. The equality holds for all n. -/
theorem normalize125 : IsNormalForm w125 w13 := by
  refine normalize_of_two (by decide) (by decide) 1 ?_ ?_ ⟨2,.refl _⟩
  · apply same
    decide_cbv
  · apply same
    decide_cbv

def w139 : Expr := ⟨[1,3,9],by simp [ZeroY.Legal]⟩
def w138 : Expr := ⟨[1,3,8],by simp [ZeroY.Legal]⟩
def w137 : Expr := ⟨[1,3,7],by simp [ZeroY.Legal]⟩
def w136 : Expr := ⟨[1,3,6],by simp [ZeroY.Legal]⟩
def w1358 : Expr := ⟨[1,3,5,8],by simp [ZeroY.Legal]⟩

theorem standard136 : Generated w136 := by
  have a := step (Expr.seed 3) w139 2 (by decide_cbv)
  have b := decrement w139 w138 [1,3] 8 (by decide) rfl rfl
  have c := decrement w138 w137 [1,3] 7 (by decide) rfl rfl
  have d := decrement w137 w136 [1,3] 6 (by decide) rfl rfl
  exact ⟨3,a.trans (b.trans (c.trans d))⟩

private theorem root1358 :
    BadAt (rootedSequence w1358.values w1358.legal) 0 1 3 2 := by
  unfold BadAt
  decide_cbv

private theorem root136 :
    BadAt (rootedSequence w136.values w136.legal) 0 1 2 1 := by
  unfold BadAt
  decide_cbv

private theorem val1358 (n : Nat) : (expand w1358 n).values =
    shortExpansion w1358 ⟨0,1,2⟩ root1358 2 n := by
  apply shortExpansion_eq _ _ _ _ _ (by decide) (by decide)
  intro c hc
  change c < 3 at hc
  have eq : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases eq with rfl | rfl | rfl <;> decide_cbv

private theorem val136 (n : Nat) : (expand w136 n).values =
    shortExpansion w136 ⟨0,1,1⟩ root136 2 n := by
  apply shortExpansion_eq _ _ _ _ _ (by decide) (by decide)
  intro c hc
  change c < 2 at hc
  have eq : c = 0 ∨ c = 1 := by omega
  rcases eq with rfl | rfl <;> decide_cbv

/-- A nonstandard word at the boundary of the counting-sequence example. -/
theorem normalize1358 : IsNormalForm w1358 w136 := by
  refine normalize_of_two (by decide) (by decide) 1 ?_ ?_ standard136
  · apply Expr.ext
    rw [val1358,val136]
    decide_cbv
  · apply Expr.ext
    rw [val1358,val136]
    decide_cbv

end OneY.Normalization.Examples

#print axioms OneY.Normalization.Examples.normalize125
#print axioms OneY.Normalization.Examples.normalize1358
