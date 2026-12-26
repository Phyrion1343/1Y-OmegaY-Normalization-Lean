import Allotment
import Criterion

/-! # Induction hypothesis at a fixed grade -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {h h' : Bar}

def Funded (A : Table) (o : Nat → Nat) (n M L g i : Nat) :=
  ∀ ⦃h t⦄, Span A o n i h t → g ≤ h.grade A o n M i → Paid A o (n*stride n M) M L i h t

def Account (A : Table) (o : Nat → Nat) (n M L g : Nat) :=
  ∀ i, Funded A o n M L g i

def Smaller (A : Table) (o : Nat → Nat) (n M L g : Nat) :=
  ∀ ⦃i h t⦄, Span A o n i h t → g < h.grade A o n M i → t+1 ≤ i+L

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
    (v : Span A o n i h t) (e : g ≤ h.grade A o n M i) : Small A i t L := by
  intro b x a u c
  rcases c with rfl|c
  · omega
  exact s (.tree c) (Nat.lt_of_le_of_lt e (v.child_up v' a u (c.live v'.ord)))

theorem Source.small (z : Source A o n M L g) (v : Span A o n i h t)
    (e : g ≤ h.grade A o n M i) : Small A i t L :=
  z.above_bound.small z.toChart z.positive v e

theorem Source.short (z : Source A o n M L g) (v : SelectedAt A i h t)
    (u : h.allowed A i) (e : g < h.grade A o n M i) : t+1 ≤ i+L := by
  obtain ⟨h',a,b,_⟩ := v.restore u o n
  exact z.above_bound a (Nat.lt_of_lt_of_le e (grade.mono (Nat.le_refl _) b))

theorem Source.width (z : Source A o n M L g) (v : Span A o n i h t)
    (e : g ≤ h.grade A o n M i) :
    t+1 ≤ i + ((maximum (n*stride n M) M L+1)*L + 1) := by
  have y := (z.small v e).width z.ord v.path
  have f := Nat.mul_le_mul_right L (z.account i v e).bound
  omega

end OneY.Normalization.Table
