import ScaleStream
import OmegaReach

/-!
The intrinsic return test is equivalent to generation from the native seeds.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion Expansion.Dynamics
variable {s t : Expr} {A B : Table} {i j k m n x : ℕ}
namespace Table

def Standard (A : Table) := ∃ s : Expr, Generated s ∧ A = code s

theorem Standard.code_iff : Standard (code s) ↔ Generated s := by
  constructor
  · rintro ⟨t,g,e⟩
    rwa [code_injective e]
  exact fun g => ⟨s,g,rfl⟩

theorem Standard.step (v : Standard A) (w : Goes B A) : Standard B := by
  obtain ⟨s,⟨k,h⟩,rfl⟩ := v
  obtain ⟨t,⟨e,n,rfl⟩,rfl⟩ := table_step w
  exact ⟨_,⟨k,h.tail n e⟩,rfl⟩

theorem Standard.comes (v : Standard A) (w : Comes B A) : Standard B := by
  rcases w with rfl|w
  · exact v
  induction w with
  | single t => exact v.step t
  | tail _ t ih => exact ih (v.step t)

theorem Standard.regular (v : Standard A) : Regular A := by
  obtain ⟨s,⟨n,h⟩,rfl⟩ := v
  induction h with
  | refl => exact Regular.small (by rw [code_n];exact Nat.le_refl _)
  | tail u k z ih => exact ih.step (code_order _) (step_table ⟨z,k,rfl⟩)

theorem Standard.short (o : Ordered A) (n : A.n ≤ 2) : Standard A := by
  obtain ⟨s,rfl⟩ := o.represent
  apply code_iff.mpr
  rw [← standard_iff]
  rw [code_n] at n
  rcases s.property with e|⟨t,e,_⟩
  · rw [e];rfl
  rw [e]
  cases t with
  | nil => rfl
  | cons a t =>
    have l : t = [] := by simpa [len,e] using n
    subst t
    change scan [] [1,a] [1,a+2] = true
    simp [scan]

theorem Regular.standard (w : Regular A) (o : Ordered A) : Standard A := by
  rcases Nat.lt_or_ge 1 A.n with n|n
  · obtain ⟨G,P,r,p⟩ := o.rise (Nat.succ_pos 0) n
    have z : Standard G := Standard.short p.ordered (Nat.le_of_eq p.width)
    exact z.comes (w.reached o p)
  exact Standard.short o (by omega)

theorem regular_iff (o : Ordered A) : Regular A ↔ Standard A :=
  ⟨fun w => w.standard o,Standard.regular⟩

end Table

theorem return_iff (s : Expr) : (code s).Regular ↔ Generated s :=
  (Table.regular_iff (code_order s)).trans Table.Standard.code_iff

theorem scan_returns (s : Expr) : standard s.val = true ↔ (code s).Regular :=
  (standard_iff s).trans (return_iff s).symm

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.return_iff
#print axioms OmegaY.Normalization.Scale.scan_returns
