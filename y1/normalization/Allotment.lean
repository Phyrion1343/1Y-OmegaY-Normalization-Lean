import Gauge

/-! # Bounds along a sequence of interval transfers -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {h h' : Bar}

/-- Terminal leaf allowed one extra place after rounding the last label. -/
structure Locked (A : Table) (o : Nat → Nat) (i t : Nat) : Prop where
  child : Child A i t
  highest : ∃ K r, Peak A t K r i ∧ o r < o i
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
def maximum (D M L : Nat) := budget ((D+1)*space D M L) L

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

end OneY.Normalization.Table
