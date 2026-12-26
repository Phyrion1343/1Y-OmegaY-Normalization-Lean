import ScaleStable
import ScalePeriod

/-!
Rank comparison inside a common suffix, with any required number of protected columns.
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
/-- A comparison available after *any* change of the first m columns. -/
def Uniform (A B : Table) (m : Nat) : Prop :=
  ∀ ⦃X Y : Table⦄ ⦃f : ℕ → ℕ⦄, Rebase A X f m → Rebase B Y f m →
    Same X Y (f m) → X.rho ≤ Y.rho

theorem Uniform.apply (h : Uniform A B m) (a : m ≤ A.n) (b : m ≤ B.n) (s : Same A B m) :
    A.rho ≤ B.rho := h (.one a) (.one b) s

theorem Uniform.change (h : Uniform A B m) (a : Rebase A X f m) (b : Rebase B Y f m) :
    Uniform X Y (f m) :=
  fun ⦃_ _ _⦄ c d s => h (a.comp c) (b.comp d) s

theorem Desc.uniform (h : Desc A B) (m : Nat) : Uniform A B m :=
  fun ⦃_ _ _⦄ a b s => le_of_lt (b.strict h a s)

/-- The first r suffix columns have to be kept for the base comparison. -/
def Guard (r d e : Nat) : Condition := fun S A B m =>
  m+r < S.n ∧ Uniform (A.take (m+r+d)) (B.take (m+r+e)) m

theorem Ins.pair (a : Ins S A m d) (b : Ins S B m e) : Same A B m := a.same.trans b.same.symm

theorem Guard.keep (s : Slot (Guard r d e) d e S A B m)
    (a : Ins T X m d) (b : Ins T Y m e) (w : m+r < T.n)
    (t : Same T S (m+r)) (u : Same X A (m+d)) (v : Same Y B (m+e)) :
    Guard r d e T X Y m := by
  have l := s.ok.1
  have eq := (a.cmp s.left u t (by omega)).cuts (by rw [a.width]; omega)
    (by rw [s.left.width]; omega)
  have eq' := (b.cmp s.right v t (by omega)).cuts (by rw [b.width]; omega)
    (by rw [s.right.width]; omega)
  exact ⟨w,by rw [eq,eq']; exact s.ok.2⟩

theorem Guard.compare (a : Ins S A m d) (b : Ins S B m e) (w : m+r ≤ S.n)
    (h : Uniform (A.take (m+r+d)) (B.take (m+r+e)) m) :
    Easy (Related (Guard r d e) d e) A B := by
  rcases Nat.eq_or_lt_of_le w with eq|l
  · have x := a.width
    have y := b.width
    rw [take_long (by omega : A.n ≤ m+r+d),take_long (by omega : B.n ≤ m+r+e)] at h
    exact .inr (h.apply (by omega) (by omega) (a.pair b))
  · exact .inl ⟨S,m,a,b,l,h⟩

theorem Guard.stable (r d e : Nat) : Stable (Guard r d e) d e where
  active := by intro S A B m s; have := s.ok.1; omega
  pop := by
    intro S A B m x s w _
    have l := s.ok.1
    have a := s.left.trim (n:=x) (by omega) (by omega)
    have b := s.right.trim (n:=x) (by omega) (by omega)
    apply Guard.compare a b (by rw [take_n]; omega)
    rw [take_take _ (by omega : m+r+d ≤ x+d),take_take _ (by omega : m+r+e ≤ x+e)]
    exact s.ok.2
  lower := by
    intro S A B m x K y s w l p
    have a := s.left.down l p
    have b := s.right.down l p
    have z := s.ok.1
    exact .inl ⟨p.down,m,a,b,Guard.keep s a b (by rw [p.down_n]; omega)
      (p.down_same.restrict (by omega))
      ((s.left.peak l p).down_same.restrict (by omega))
      ((s.right.peak l p).down_same.restrict (by omega))⟩
  first := by
    intro S A B m x K y T X Y s w p a b l c u v _
    have z := s.ok.1
    exact Guard.keep s a b (by omega)
      ((c.restrict (by omega)).trans (p.down_same.restrict (by omega))) u v
  second := by
    intro S A B m x K y T X Y s w p t f a b z c h _
    have l := s.ok.1
    have u : f (m+r+d) = f m+r+d := by rw [z.linear (by omega : m ≤ m+r+d)]; omega
    have v : f (m+r+e) = f m+r+e := by rw [z.linear (by omega : m ≤ m+r+e)]; omega
    refine ⟨by rw [z.width,z.linear z.size]; omega,?_⟩
    rw [← u,← v]
    exact s.ok.2.change (c.trim (by omega) (by rw [s.left.width]; omega))
      (h.trim (by omega) (by rw [s.right.width]; omega))

/-- The common-suffix lemma, with a protected initial segment of length r. -/
theorem context (a : Ins S A m d) (b : Ins S B m e) (w : m+r ≤ S.n)
    (h : Uniform (A.take (m+r+d)) (B.take (m+r+e)) m) : A.rho ≤ B.rho :=
  (Guard.compare a b w h).elim (Guard.stable r d e).preserved.compare id

/-- In particular an expansion path can be used inside a larger expression. -/
theorem context_desc (a : Ins S A m d) (b : Ins S B m e)
    (h : Desc (A.take (m+d)) (B.take (m+e))) : A.rho ≤ B.rho :=
  context (r:=0) a b a.size (h.uniform m)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.context
#print axioms OmegaY.Normalization.Scale.Table.context_desc
