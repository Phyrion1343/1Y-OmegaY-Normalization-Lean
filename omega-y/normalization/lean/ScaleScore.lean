import ScaleBar

/-!
Finite bounds and strict increase from an interval to any selected non-leaf child.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}
theorem Zone.limit (f : Zone A o n i h t) (v' : Chart A o n M) :
    h.grade A o n M i < n * stride n M :=
  v'.total (f.path.live v'.ord) _

theorem Zone.child_up (f : Zone A o n i h t) (v' : Chart A o n M)
    (a : Child A i j) (u : j ≤ t) (l : Live A j) :
    h.grade A o n M i < treeGrade A o n M j := by
  cases h with
  | base => exact v'.up a l
  | row K =>
    have m := a.path.live v'.ord
    have g := (v'.tags l).above a
    rcases g.1.eq_or_lt with e|e
    case inr => exact grade.up e
    obtain ⟨J,z⟩ := g.2 e
    have b := z.label.strong (f.under.at_child v'.ord a u)
    change K < J ∨ K = J ∧ ¬Static A i K at b
    have p := v'.tags.pool v'.ord m (loc z.label.bit) (v'.levels z.label.bit)
    unfold treeGrade;rw [z.bill e]
    apply grade.lt e.le p
    have y := b.resolve_right (fun w => w.2 (w.1.symm ▸ z.quiet))
    exact WithBot.coe_lt_coe.mpr ((z.barrier l v'.ord).strict v'.tags v'.ord m f.valid.1.1 y)

theorem Bar.allowed_of_valid (v : h.valid A o n i) : h.allowed A i := by
  cases h with
  | base => trivial
  | row => exact v.1

theorem SelectedAt.restore (b : SelectedAt A i h t) (g : h.allowed A i) (o : Nat → Nat) (n : Nat) :
    ∃ h', Zone A o n i h' t ∧ h.rate A o n i ≤ h'.rate A o n i ∧
      (Clean A i h' t → Clean A i h t) := by
  by_cases z : h.valid A o n i
  · exact ⟨h,⟨z,b⟩,le_rfl,fun e => e⟩
  cases h with
  | base => exact False.elim (z trivial)
  | row k =>
    exact ⟨.base,.tree b.path,le_of_not_gt (fun y => z ⟨g,y⟩),fun c => c.base⟩

theorem Zone.score (h : Bar) (l : h.valid A o n i) :
    fee A o i ≤ h.rate A o n i := by
  cases h with
  | base => exact le_rfl
  | row => exact l.2.le

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Zone.limit
#print axioms OmegaY.Normalization.Scale.Table.Zone.child_up
