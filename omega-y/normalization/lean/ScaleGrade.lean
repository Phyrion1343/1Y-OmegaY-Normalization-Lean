import ScalePrice

/-!
Numerical grades count bounded contracted addresses and then compare the non-leaf origins.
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
theorem Chart.lower_root (v : Chart A o n M) (l : Live A i)
    (b : A K K.q i) (u : fee A o i < price A o i K) : o K.q < o i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have m := touch b
    have w := v.ord
    refine (v.tags.along w (.inr m) l).lt_of_ne ?_
    intro e
    obtain ⟨d,t,f,g⟩ := finite_pick (fun d => Touch A d i) i ⟨_,m.lt,m⟩
    have c : Child A d i := ⟨f,fun s h => s.not_ge (g _ h.lt h)⟩
    have s := g _ m.lt m
    have a := v.tags.along w ((show Contains A K.q i from .inr m).earlier (.inr f) s)
      (f.live w)
    have z := (v.tags l).above c
    have h := le_antisymm z.1 (e.ge.trans a)
    obtain ⟨J,y⟩ := z.2 h
    rcases s.eq_or_lt with j|j
    · have r : A K d i := by rw [← j];exact b
      rw [y.bill_at h] at u
      exact u.not_ge (v.row_price l (dest r) (dest y.label.bit) (y.label.high r))
    have p := (y.same j).mpr b
    have r := c.collapse_pre h (valid b) ((Addr.size_eq (pos b)).trans_le j)
    have g' : fee A o d < price A o d K := by
      rw [price,r]
      exact (v.fee_lt c l h).trans u
    exact (ih _ t (f.live w) p g').ne (e.trans h.symm)

noncomputable def stride (n M : ℕ) := (Addr.pool_finite n M).toFinset.card + 1

noncomputable def index (n M : ℕ) (u : Price) :=
  ((Addr.pool_finite n M).toFinset.filter (fun k : Addr => (k : Price) ≤ u)).card

noncomputable def grade (o : ℕ → ℕ) (n M i : ℕ) (u : Price) :=
  o i * stride n M + index n M u

noncomputable def treeGrade (A : Table) (o : ℕ → ℕ) (n M i : Nat) :=
  grade o n M i (fee A o i)

variable {a' b' : Price}

theorem index.bound : index n M a' < stride n M :=
  Nat.lt_succ_of_le (Finset.card_filter_le _ _)

theorem index.mono (u : a' ≤ b') : index n M a' ≤ index n M b' :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ s => s.trans u))

theorem index.strict (b : K ∈ Addr.pool n M) (u : a' < (K : Price)) :
    index n M a' < index n M K := by
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_right _ (fun _ _ s => s.trans u.le),?_⟩
  intro v
  have h := v (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr b,le_refl _⟩)
  exact u.not_ge (Finset.mem_filter.mp h).2

theorem grade.mono (e : o i ≤ o' j) (l : a' ≤ b') :
    grade o n M i a' ≤ grade o' n M j b' :=
  Nat.add_le_add (Nat.mul_le_mul_right _ e) (index.mono l)

theorem grade.lt (e : o i ≤ o' j) (b : K ∈ Addr.pool n M) (l : a' < (K : Price)) :
    grade o n M i a' < grade o' n M j K :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ e) (index.strict b l)

theorem grade.up (e : o i < o' j) : grade o n M i a' < grade o' n M j b' := by
  have h := Nat.mul_le_mul_right (stride n M) e
  rw [Nat.succ_mul] at h
  have := index.bound (n:=n) (M:=M) (a':=a')
  unfold grade;omega

theorem Chart.total (v : Chart A o n M) (l : Live A i) (p : Price) :
    grade o n M i p < n * stride n M := by
  have h := Nat.mul_le_mul_right (stride n M) (v.tags l).bound
  rw [Nat.succ_mul] at h
  have := index.bound (n:=n) (M:=M) (a':=p)
  unfold grade;omega

namespace Chart
variable (v' : Chart A o n M)
include v'

theorem tree_limit (l : Live A i) : treeGrade A o n M i < n * stride n M :=
  v'.total l _

theorem up (f : Child A i j) (l : Live A j) :
    treeGrade A o n M i < treeGrade A o n M j := by
  have y := f.path.live v'.ord
  have g := (v'.tags l).above f
  rcases g.1.eq_or_lt with e|e
  case inr => exact grade.up e
  obtain ⟨K,z⟩ := g.2 e
  have b := v'.tags.pool v'.ord y (loc z.label.bit) (v'.levels z.label.bit)
  unfold treeGrade;rw [z.bill e]
  exact grade.lt e.le b (v'.above y (z.barrier l v'.ord))

theorem asc (b : Touch A i j) (l : Live A j) :
    treeGrade A o n M i < treeGrade A o n M j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨d,u,m,g⟩ := finite_pick (fun d => Touch A d j) j ⟨i,b.lt,b⟩
    have v : Child A d j := ⟨m,fun x y => Nat.not_le_of_lt x (g _ y.lt y)⟩
    have t := v'.up v l
    rcases Nat.eq_or_lt_of_le (g i b.lt b) with e|e
    · rwa [e]
    exact Nat.lt_trans (ih _ u (b.earlier m e) (m.live v'.ord)) t
end Chart

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Chart.up
#print axioms OmegaY.Normalization.Scale.Table.Chart.lower_root
