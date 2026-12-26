import ScaleSpacer

/-!
The auxiliary child has the exact threshold of the first seam. It is accepted after the projected prefix.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
def bud (A : Table) (a t : Nat) : Column :=
  fun k i => i ≤ a ∧ A k i t ∧ A k a t

theorem bud_fits (A : Table) (a t : Nat) : Fits A.bit (a+1) (bud A a t) := by
  refine ⟨fun ⦃_ _⦄ z => ⟨loc z.2.1,Nat.lt_succ_of_le z.1⟩,?_,?_,?_,?_⟩
  · intro k i g j z v l
    constructor
    · exact fun s => (branch z.2.1 v l).mp s.2.1
    intro h
    have e := (branch z.2.1 v l).mpr h
    have u := v.trans_le z.1
    exact ⟨u.le,e,lower z.2.2 (dest ((branch z.2.2 u l).mp e)) l⟩
  · intro k i g z v l
    have e := lower z.2.1 v l
    refine ⟨z.1,e,?_⟩
    rcases z.1.eq_or_lt with rfl|u
    · exact e
    exact lower z.2.2 (dest ((branch z.2.2 u l).mp e)) l
  · exact (A.fits t).finite.subset (fun _ ⟨i,h⟩ => ⟨i,h.2.1⟩)
  intro k i z
  apply Dom.trans _ (order z.2.1)
  exact fun ⦃_ _⦄ _ v w => (w v.2.1).elim

def twig (A : Table) (a t : Nat) := A.put (a+1) _ (bud_fits A a t)

namespace twig

theorem width : (twig A a t).n = a+1+1 := rfl
theorem same : Same (twig A a t) A (a+1) := put_same _
theorem last : (twig A a t) M i (a+1) ↔ i ≤ a ∧ A M i t ∧ A M a t :=
  put_last _
theorem link : (twig A a t) M a (a+1) ↔ A M a t :=
  last.trans ⟨fun z => z.2.2,fun z => ⟨Nat.le_refl _,z,z⟩⟩

theorem left (l : i < a) (b : (twig A a t) M i (a+1)) : A M i a :=
  (branch (last.mp b).2.2 l le_rfl).mp (last.mp b).2.1

theorem ordered (o : Ordered A) : Ordered (twig A a t) := by
  apply o.put
  intro j z
  have d : Dom (bud A a t) (col A a) j := by
    intro i k u v w
    exact False.elim (w ((branch v.2.2 (u.trans_le (Nat.le_of_lt_succ z)) le_rfl).mp v.2.1))
  rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|l
  · exact d
  exact d.trans (o l)

theorem uses (u : Uses (twig A a t) (a+1) a M) : A M a t := by
  obtain ⟨j,e,v⟩ := u
  have w := bound v
  rw [width] at w
  rw [show j = a+1 by omega] at v
  exact link.mp v

theorem covers (s : Same A B (a+1)) (z : (twig A a t) M i (a+1))
    (e : B M a j) : B M i j := by
  rcases Nat.eq_or_lt_of_le (last.mp z).1 with v|v
  · rwa [v]
  exact (branch e v le_rfl).mpr ((s (Nat.lt_succ_self _)).mp (left v z))

end twig

namespace Gate

variable (u : Gate A)

abbrev childTable := twig u.X u.a u.anchor

theorem child_low {M} (z : u.X M u.a u.anchor) :
    M < u.H :=
  (u.root.edge_iff.mp ((u.clash.seam le_rfl).mp z)).2

theorem child_ok {M i} (z : u.childTable M i (u.a+1)) :
    u.G M i u.m := by
  have v := (twig.last.mp z).2.2
  exact twig.covers (Plan.Gate_start u) z
    ((u.root.right_iff (Nat.le_refl _)).mp ((u.clash.seam (Nat.le_refl _)).mp v)).1

theorem child_allow (u : Gate A) (l : u.a < i) (b : i ≤ u.m) :
    Allows u.childTable u.X (u.a+1) i (u.a+1) := by
  intro M j v z w
  rcases Nat.eq_or_lt_of_le b with e|e
  · subst i
    apply False.elim;apply w
    apply (u.clash.front (Nat.lt_succ_self _)).mpr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with h|h
    · subst j
      exact (u.clash.seam (Nat.le_refl _)).mp (twig.link.mp z)
    exact (u.root.left_iff h).mpr (((Plan.Gate_start u) (Nat.lt_succ_self _)).mp
      (twig.left h z))
  obtain ⟨t,k',h,g,p,m⟩ := u.generator e (Nat.lt_of_le_of_lt
    (Nat.le_of_lt_succ v) l) (u.child_ok z) (fun y => w ((u.clash.same e).mpr y))
  exact ⟨_,_,h,(u.clash.same e).mpr p,fun _ z' => m (u.child_ok z')⟩

end Gate

theorem Plan.child_accept {u : Gate A} (p : Plan u) : Accept u.childTable p.F (u.a+1) := by
  intro j t l w v z
  rw [p.slice.left] at w
  change t < u.a+1+1 at z
  rw [show t = u.a+1 by omega]
  have h := u.child_allow l (Nat.le_trans (Nat.le_of_lt_succ w) u.stop)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with e|e
  · subst j
    exact h.larger p.higher l p.same.symm
  exact h.change p.same e

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.child_accept
