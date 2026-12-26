import ScaleGauge

/-!
Two child-count bounds. Their uniform propagation implies well-foundedness of the rewrite relation.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat} {K J H P : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}

/-- Terminal leaf allowed one extra place after rounding the last label. -/
structure Locked (A : Table) (o : Nat → Nat) (i t : Nat) : Prop where
  child : Child A i t
  highest : ∃ K, Peak A t K i ∧ o K.q < o i
  ends : ∀ ⦃j⦄, Contains A j i → o j = o i → LastIn A j t

theorem Locked.stop (e : Locked A o i t) : LastIn A i t :=
  e.ends (.inl rfl) rfl

theorem Locked.last (e : Locked A o i t) (w : Ordered A) (v : Touch A i j) : j ≤ t :=
  e.stop.ends (Nat.le_of_lt e.child.path.lt) w (.inr v)

noncomputable def allowance (A : Table) (o : Nat → Nat) (i t : Nat) :=
  by classical exact if Locked A o i t then 1 else 0

theorem Locked.one (e : Locked A o i t) : A.allowance o i t = 1 := if_pos e

theorem unlocked (e : ¬Locked A o i t) : A.allowance o i t = 0 := if_neg e

theorem allowance.le (A : Table) (o : Nat → Nat) (i t : Nat) :
    A.allowance o i t ≤ 1 := by unfold allowance;split <;> omega

theorem allowance.carries (h : Locked A o i t → Locked B p₀ j u) :
    A.allowance o i t ≤ B.allowance p₀ j u := by
  by_cases z : Locked A o i t
  · rw [z.one,(h z).one]
  rw [unlocked z];exact Nat.zero_le _

def budget (g L : Nat) := (g+2)*(L+2)
noncomputable def maximum (D M L : Nat) := budget ((D+1)*space D M L) L

theorem budget.mono (s : u ≤ v) : budget u L ≤ budget v L :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right s _)

theorem budget.start (g L : Nat) : L+L+2 ≤ budget g L := by
  have h := budget.mono (L:=L) (Nat.zero_le g)
  unfold budget at *
  rw [show (0:Nat)+2 = 2 by rfl,Nat.two_mul] at h; omega

theorem budget.raise (s : u < v) : budget u L + L + 2 ≤ budget v L := by
  have h := budget.mono (L:=L) s
  rw [show budget (u+1) L = budget u L + (L+2) by
    unfold budget;rw [show u+1+2 = (u+2)+1 by omega,Nat.succ_mul]] at h
  omega

/-- When comparisons are still outstanding, the bound uses the current
prefix. After they pass, one extra terminal child is possible. -/
structure Paid (A : Table) (o : Nat → Nat) (D M L i : Nat) (h : Bar) (t : Nat) : Prop where
  full : degree A i t ≤ maximum D M L + allowance A o i t
  pending : ¬Clean A i h t → degree A i t ≤ budget (gauge A D M L i) L

theorem Paid.small (s : degree B j u ≤ L+L+2) : Paid B p₀ D M L j h' u := by
  exact ⟨Nat.le_trans (Nat.le_trans s (budget.start _ _)) (Nat.le_add_right _ _),
    fun _ => Nat.le_trans s (budget.start _ _)⟩

theorem Paid.clean (s : degree B j u ≤ maximum D M L + allowance B p₀ j u)
    (b : Clean B j h' u) : Paid B p₀ D M L j h' u := ⟨s,fun e => False.elim (e b)⟩

theorem Paid.coarsen (p : Paid A o D M L i h t) (c : Clean A i h t → Clean A i h' t) :
    Paid A o D M L i h' t :=
  ⟨p.full,fun e => p.pending (mt c e)⟩


theorem Paid.project (p : Paid A o D M L i h t)
    (c : Clean B j h' u)
    (z : degree B j u + allowance A o i t ≤ degree A i t + allowance B p₀ j u) :
    Paid B p₀ D M L j h' u :=
  Paid.clean (by have := p.full;omega) c

theorem Paid.move (p : Paid A o D M L i h t)
    (s : degree B j u ≤ degree A i t)
    (b : degree A i t = degree B j u → Locked A o i t → Locked B p₀ j u)
    (c : Clean A i h t → Clean B j h' u)
    (g : j+L < u → gauge A D M L i ≤ gauge B D M L j) :
    Paid B p₀ D M L j h' u := by
  constructor
  · have v := p.full
    rcases Nat.eq_or_lt_of_le s with l|l
    · have := allowance.carries (b l.symm)
      omega
    have := allowance.le A o i t;omega
  intro y
  rcases Nat.lt_or_ge (j+L) u with l|l
  · exact s.trans ((p.pending (mt c y)).trans (budget.mono (g l)))
  have := degree.le B j u
  have m := budget.start (gauge B D M L j) L
  omega

theorem Paid.failed (p : Paid A o D M L i h t) (l : A.depth i ≤ D)
    (b : ¬Clean A i h t) (z : degree B j u ≤ degree A i t + L + 2)
    (g : j+L < u → ¬Clean B j h' u →
       gauge A D M L i < gauge B D M L j ∨
       gauge A D M L i ≤ gauge B D M L j ∧ degree B j u ≤ degree A i t) :
    Paid B p₀ D M L j h' u := by
  have f := p.pending b
  constructor
  · have a := budget.raise (L:=L) (gauge.bound l M L)
    unfold maximum;omega
  intro y
  rcases Nat.lt_or_ge (j+L) u with s|s
  · rcases g s y with e|⟨e,h⟩
    · have := budget.raise (L:=L) e;omega
    exact h.trans (f.trans (budget.mono e))
  have := degree.le B j u
  have m := budget.start (gauge B D M L j) L
  omega

theorem Paid.bound (p : Paid A o D M L i h t) :
    degree A i t ≤ maximum D M L + 1 :=
  p.full.trans (Nat.add_le_add_left (allowance.le _ _ _ _) _)

def Bounded := ∀ s, March s → ∃ m, ∀ i, (s i).n ≤ m

theorem Bounded.terminates (h : Bounded) : WellFounded (flip CoreStep) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f,g⟩
  have v : March f := g
  obtain ⟨m,w⟩ := h f v
  obtain ⟨i,t⟩ := v.unbounded m
  exact Nat.not_le_of_lt t (w i)

abbrev Run := Relation.ReflTransGen CoreStep

theorem Run.edits (h : Run A B) : Edits A B := by
  induction h with
  | refl => exact .refl
  | tail _ t ih => exact ih.tail (CoreStep.edit t)

theorem Bounded.finishes (h : Bounded) (A : Table) :
    ∃ B, Run A B ∧ ¬∃ C, CoreStep B C := by
  induction A using h.terminates.induction with
  | h A ih =>
    by_cases v : ∃ C, CoreStep A C
    · obtain ⟨C,t⟩ := v
      obtain ⟨B,u,w⟩ := ih C t
      exact ⟨B,Relation.ReflTransGen.head t u,w⟩
    exact ⟨A,.refl,v⟩

theorem Bounded.completes (h : Bounded) (s : Expansion.Dynamics.Expr) {A : Table} (u : Edits (code s) A) :
    Run A (code (normal s)) := by
  obtain ⟨B,r,w⟩ := h.finishes A
  rw [← Edits.normal (u.trans r.edits) w];exact r

def Funded (A : Table) (o : Nat → Nat) (n M L g i : Nat) :=
  ∀ ⦃h t⦄, Zone A o n i h t → g ≤ h.grade A o n M i → Paid A o (n*stride n M) M L i h t

def Account (A : Table) (o : Nat → Nat) (n M L g : Nat) :=
  ∀ i, Funded A o n M L g i

def Smaller (A : Table) (o : Nat → Nat) (n M L g : Nat) :=
  ∀ ⦃i h t⦄, Zone A o n i h t → g < h.grade A o n M i → t+1 ≤ i+L

structure Source (A : Table) (o : Nat → Nat) (n M L g : Nat) : Prop extends Chart A o n M where
  positive : 0 < L
  above_bound : Smaller A o n M L g
  account : Account A o n M L g

theorem Funded.back (z : Funded A o n M L g i) (v : SelectedAt A i h t)
    (u : h.allowed A i) (e : g ≤ h.grade A o n M i) :
    Paid A o (n*stride n M) M L i h t := by
  obtain ⟨h',a,b,c⟩ := v.restore u o n
  exact (z a (Nat.le_trans e (grade.mono (Nat.le_refl _) b))).coarsen c

theorem Source.back (z : Source A o n M L g) (v : SelectedAt A i h t)
    (u : h.allowed A i) (e : g ≤ h.grade A o n M i) :
    Paid A o (n*stride n M) M L i h t :=
  (z.account _).back v u e

theorem Smaller.small (s : Smaller A o n M L g) (v' : Chart A o n M) (p : 0 < L)
    (v : Zone A o n i h t) (e : g ≤ h.grade A o n M i) : Small A i t L := by
  intro b x a u c
  rcases c with rfl|c
  · omega
  exact s (.tree c) (Nat.lt_of_le_of_lt e (v.child_up v' a u (c.live v'.ord)))

theorem Source.small (z : Source A o n M L g) (v : Zone A o n i h t)
    (e : g ≤ h.grade A o n M i) : Small A i t L :=
  z.above_bound.small z.toChart z.positive v e

theorem Source.short (z : Source A o n M L g) (v : SelectedAt A i h t)
    (u : h.allowed A i) (e : g < h.grade A o n M i) : t+1 ≤ i+L := by
  obtain ⟨h',a,b,_⟩ := v.restore u o n
  exact z.above_bound a (Nat.lt_of_lt_of_le e (grade.mono (Nat.le_refl _) b))

theorem Source.width (z : Source A o n M L g) (v : Zone A o n i h t)
    (e : g ≤ h.grade A o n M i) :
    t+1 ≤ i + ((maximum (n*stride n M) M L+1)*L + 1) := by
  have y := (z.small v e).width z.ord v.path
  have f := Nat.mul_le_mul_right L (z.account i v e).bound
  omega

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Bounded.terminates
#print axioms OmegaY.Normalization.Scale.Table.Source.width
