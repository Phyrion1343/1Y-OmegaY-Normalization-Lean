import KeepLock

/-! # Unconditional termination and reachability of the unique normal form -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {w : Gate A} {plan : Plan w} {h : Bar}

namespace PulledInterval
variable (p' : PulledInterval plan S F B c o p₀ n M L g i h t)
include p'
local notation "μ" => push w.a w.d
local notation "π" => pull w.a w.d

theorem earlier_selection (l : i < j) (u : j < t) :
    SelectedAt A (μ i) (h.map μ) (μ j) := by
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
    have b := grade.up (p₀:=o) (v:=(h.map μ).rate A o n (μ i)) e (p'.part.rate_bound p'.new)
    have z := p'.old.short v p'.allowed (Nat.lt_of_le_of_lt p'.value b)
    rw [push_right _ g',push_right _ (by omega : w.a ≤ t)] at z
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

theorem core_reaches (s : ZeroY.Expr) {A : Table} (h : Edits (code s) A) :
    Run A (code (normalForm s)) := bounded.completes s h

theorem core_normalizes (s : ZeroY.Expr) :
    Run (code s) (code (normalForm s)) := core_reaches s .refl

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.core_terminates
#print axioms OneY.Normalization.Table.core_normalizes
