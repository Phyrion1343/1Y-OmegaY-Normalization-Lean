import ScaleKeepLock

/-!
Unconditional strong normalization. Every strategy restricted to the earliest shortest guarded steps terminates, and every finite preliminary edit trace can be completed to the same normal form.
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
variable {w : Gate A} {plan : Plan w}
namespace PulledInterval
variable (p' : PulledInterval plan S F B c o p₀ n M L g i h t)
include p'
local notation "μ" => push w.a w.d
local notation "π" => pull w.a w.d

theorem earlier_selection (l : i < j) (u : j < t) :
    SelectedAt A (μ i) (h.map (μ)) (μ j) := by
  have l' := p'.left
  have j' := Nat.lt_of_lt_of_le u p'.right
  obtain ⟨a,y,g'⟩ := p'.part.under.earlier p'.new.ord l (Nat.le_of_lt u)
  have a' := y.path.lt
  have m := g'.le
  exact ⟨_,p'.earlier_strong (by omega) y,(p'.seg.prior.path' j').mpr g'⟩

theorem paid : Paid B p₀ (n*stride n M) M L i h t := by
  have l := p'.part.lt
  have y := p'.degree_eq (Nat.le_of_lt l) p'.right
  have g' := p'.left
  rcases p'.old_or_gain with v|⟨_,v⟩
  · rcases Nat.eq_or_lt_of_le (p'.tag_le (Nat.le_of_lt p'.before)) with e|e
    · have p := p'.old.back v p'.allowed p'.grade_le
      apply p.project p'.clean
      rw [y]
      exact Nat.add_le_add_left (allowance.carries fun b => p'.locked b e) _
    have b : h.grade B p₀ n M i < (h.map (μ)).grade A o n M (μ i) := grade.up e
    have z := p'.old.short v p'.allowed (Nat.lt_of_le_of_lt p'.value b)
    rw [push_right g',push_right (by omega : w.a ≤ t)] at z
    exact Paid.small (by have := degree.le B i t;omega)
  by_cases u : t ≤ i+1
  · exact Paid.small (by have := degree.le B i t;omega)
  have z := p'.earlier_selection (by omega : i < t-1) (by omega)
  have p := p'.old.back z p'.allowed p'.grade_le
  have n' : ¬Locked A o (μ i) (μ (t-1)) := fun w' =>
    Nat.not_le_of_lt (push_strict w.a w.d (by omega : t-1 < t))
      (w'.last p'.old.ord p'.old_path)
  have q := p'.degree_eq (by omega : i ≤ t-1) (by have := p'.right;omega)
  apply p.project p'.clean
  rw [unlocked n',v.one,← q]
  have := degree.cover B i (t-1) t
  omega
end PulledInterval


theorem front_funds : FrontFunds := by
  intro A B S F o p n M L g c i w plan z m v a' l e h t f y
  rcases Nat.lt_or_ge w.a i with i'|i'
  · have j := (a'.segment v).inside i' e f.path
    exact PulledInterval.paid (plan:=plan)
      ⟨z,m,v,a',l,f,y,Nat.le_of_lt i',j,fun q => False.elim (Nat.ne_of_gt i' q)⟩
  rcases Nat.lt_or_ge t w.x with x|x
  · exact a'.pays_early z v l.left i' f y x
  rcases Nat.eq_or_lt_of_le i' with j|j
  case inr => exact a'.before_head z m l f y j x
  subst i
  by_cases b : SelectedAt A w.a h w.last
  · exact a'.old_paid z m l f y (Nat.le_refl _) x b
  have u : t ≤ w.x := Nat.le_of_not_lt (fun q => b (a'.head_after f q).1)
  exact PulledInterval.paid (plan:=plan)
    ⟨z,m,v,a',l,f,y,Nat.le_refl _,u,fun _ => b⟩

theorem passes : Passes := front_funds.passes

theorem bounded : Bounded := passes.bounded

/-- Any execution of the earliest failure, shortest period, guarded
rewrite terminates. No bound on its intermediate widths is assumed. -/
theorem core_terminates : WellFounded (flip CoreStep) := bounded.terminates

theorem core_reaches (s : Expansion.Dynamics.Expr) {A : Table} (h : Edits (code s) A) :
    Run A (code (normal s)) := bounded.completes s h

theorem core_normalizes (s : Expansion.Dynamics.Expr) :
    Run (code s) (code (normal s)) := core_reaches s .refl

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.front_funds
#print axioms OmegaY.Normalization.Scale.Table.passes
#print axioms OmegaY.Normalization.Scale.Table.bounded
#print axioms OmegaY.Normalization.Scale.Table.core_terminates
#print axioms OmegaY.Normalization.Scale.Table.core_reaches
#print axioms OmegaY.Normalization.Scale.Table.core_normalizes
