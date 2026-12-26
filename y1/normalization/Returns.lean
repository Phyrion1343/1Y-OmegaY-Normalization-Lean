import Stream
import Scan

/-! # The return inequalities characterize the native standard family -/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s t : Expr} {A B : Table}

namespace Table

def Standard (A : Table) := ∃ s : Expr, Generated s ∧ A = code s

theorem Standard.code_iff : Standard (code s) ↔ Generated s := by
  constructor
  · rintro ⟨t,g,e⟩
    rwa [code_injective e]
  exact fun g => ⟨s,g,rfl⟩

theorem Standard.step (v : Standard A) (w : Goes B A) : Standard B := by
  obtain ⟨s,h,rfl⟩ := v
  obtain ⟨t,r,rfl⟩ := table_step w
  exact ⟨t,path_generated h (path_of_step r),rfl⟩

theorem Standard.comes (v : Standard A) (w : Comes B A) : Standard B := by
  rcases w with rfl|w
  · exact v
  induction w with
  | single t => exact v.step t
  | tail _ t ih => exact ih (v.step t)

theorem Standard.regular (v : Standard A) : Regular A := by
  obtain ⟨s,⟨n,h⟩,rfl⟩ := v
  have aux {s t : Expr} (d : StrictDescent s t) (q : Regular (code t)) :
      Regular (code s) := by
    induction d with
    | single e => exact q.step (code_ordered _) (step_table e)
    | tail _ e ih => exact ih (q.step (code_ordered _) (step_table e))
  have z : Regular (code (Expr.seed n)) := Regular.small (by exact Nat.le_refl _)
  rcases h.eq_or_strictDescent with rfl|b
  · exact z
  exact aux b z

theorem Standard.short (o : Ordered A) (n : A.n ≤ 2) : Standard A := by
  obtain ⟨s,rfl⟩ := o.represent
  apply code_iff.mpr
  rw [← standard_iff,isStandard]
  change s.values.length ≤ 2 at n
  split
  next h =>
    unfold afterRaise
    rw [show s.values.length-(1+1) = 0 by omega];rfl
  rfl

theorem Regular.standard (w : Regular A) (o : Ordered A) : Standard A := by
  rcases Nat.lt_or_ge 1 A.n with n|n
  · obtain ⟨G,K,q,r,p⟩ := o.rise (Nat.succ_pos 0) n
    have z : Standard G := Standard.short p.ordered (Nat.le_of_eq p.width)
    exact z.comes (w.reached o p)
  exact Standard.short o (by omega)

theorem regular_iff (o : Ordered A) : Regular A ↔ Standard A :=
  ⟨fun w => w.standard o,Standard.regular⟩

end Table

theorem return_iff (s : Expr) : (code s).Regular ↔ Generated s :=
  (Table.regular_iff (code_ordered s)).trans Table.Standard.code_iff

theorem scan_returns (s : Expr) : isStandard s = true ↔ (code s).Regular :=
  (standard_iff s).trans (return_iff s).symm

end OneY.Normalization

#print axioms OneY.Normalization.return_iff
