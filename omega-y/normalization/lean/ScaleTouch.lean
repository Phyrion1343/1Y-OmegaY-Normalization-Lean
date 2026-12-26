import ScaleContext

/-!
Base paths survive lowering except possibly at the root itself. Losing that path makes the next copy independent.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
abbrev Touch := BelowCol
theorem touch (e : A h i j) : Touch A i j := ⟨_,e⟩
theorem BelowCol.lt (e : BelowCol A i j) : i < j := e.left
theorem BelowCol.map (e : BelowCol A i j) (p : Injects A B f) : BelowCol B (f i) (f j) :=
  e.elim fun _ t => touch (p.apply t)

theorem BelowCol.change (e : BelowCol A i j) (p : Same B A n) (l : j < n) : BelowCol B i j :=
  e.elim fun _ t => touch ((p l).mpr t)

theorem BelowCol.earlier (a : BelowCol A i t) (b : BelowCol A j t) (l : i < j) : BelowCol A i j :=
  a.chain b l

theorem Peak.survives (p : Peak A x P y) (e : Touch A i x) (l : i ≠ y) :
    Touch p.down i x := by
  obtain ⟨g,u⟩ := e
  rcases lt_or_gt_of_ne l with t|t
  · exact touch ((p.left_iff t).mpr ((branch p.bit t (p.high u).1).mp u))
  exact touch ((p.far_iff t).mpr u)

theorem Peak.lower_touch (p : Peak A x P y) (a : y ≤ i) (b : Touch p.down i x) :
    Touch p.down y x := p.hook a b

theorem Slide.middle (p : Slide A B m d n) (l : j < n) (r : m < j)
    (a : m ≤ i) (b : i < m+d) (e : B g i (μ j)) : B g i (m+d) := by
  have u := Group.pushPull m d i
  rw [pull_gap a b.le] at u
  have z := (p.back l r u e).1
  rw [push_at] at z
  exact z.resolve_left (fun t => b.ne t.1)

theorem Virtual.independent {p : Peak A (m+d) P m} (v : Virtual p V)
    (w : A.n = m+d+1) (e : ¬ Touch p.down m (m+d)) : Ins A V m d := by
  have h : Slide A V m d (m+d+1) := by simpa using v.packed
  have vw := v.width
  have no : ∀ {k i}, m ≤ i → ¬ V k i (m+d) :=
    fun t a => e (p.lower_touch t (touch ((v.start (Nat.lt_succ_self _)).mp a)))
  refine ⟨by omega,by omega,?_,?_⟩
  · intro k i j l
    exact h.base (by omega)
  intro k i j a b c z
  have t := bound z
  rcases Nat.eq_or_lt_of_le c with r|r
  · subst j; exact no a z
  have u : m < j-d := by omega
  rw [show j = push m d (j-d) by rw [push_right u.le];omega] at z
  exact no a (h.middle (by omega : j-d < m+d+1) u a b z)

end Table

end OmegaY.Normalization.Scale
