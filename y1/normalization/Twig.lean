import PickBounds
import Spacer

/-! # A final child of the projection anchor -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat} {v t : Nat}

/-- Keep the bits through column a which the next seam can see at a.
This gives a child at the predecessor of the controller height. -/
def bud (A : Table) (a t : Nat) : Column :=
  fun k q i => i ≤ a ∧ A k q i t ∧ A k q a t

theorem bud_fits (A : Table) (a t : Nat) : Fits A.bit (a+1) (bud A a t) := by
  obtain ⟨m,f⟩ := A.finite
  refine ⟨fun z => ⟨le z.2.1,Nat.lt_succ_of_le z.1⟩,fun z => source z.2.1,
    fun z w => prior z.2.1 w.2.1,?_,?_,?_,m,fun z => f z.2.1⟩
  · intro k q i j z v
    exact ⟨fun x => (branch z.2.1 v).mp x.2.1,
      fun x => ⟨Nat.le_trans (Nat.le_of_lt v) z.1,(branch z.2.1 v).mpr x,z.2.2⟩⟩
  · exact fun z w => ⟨z.1,refine z.2.1 w,refine z.2.2 w⟩
  · intro k K q i z v
    have e := layer z.2.1 v
    refine ⟨z.1,e,?_⟩
    rcases Nat.eq_or_lt_of_le z.1 with rfl|l
    · exact e
    exact refine (layer z.2.2 v) (layer ((branch z.2.2 l).mp z.2.1) v)

def twig (A : Table) (a t : Nat) := A.put (a+1) _ (bud_fits A a t)

namespace twig

theorem width : (twig A a t).n = a+1+1 := rfl
theorem same : Same (twig A a t) A (a+1) := put_same _
theorem last : (twig A a t) k q i (a+1) ↔ i ≤ a ∧ A k q i t ∧ A k q a t :=
  put_last _
theorem link : (twig A a t) k q a (a+1) ↔ A k q a t :=
  last.trans ⟨fun z => z.2.2,fun z => ⟨Nat.le_refl _,z,z⟩⟩

theorem left (l : i < a) (b : (twig A a t) k q i (a+1)) : A k q i a :=
  (branch (last.mp b).2.2 l).mp (last.mp b).2.1

theorem ordered (o : Ordered A) : Ordered (twig A a t) := by
  intro j x h k q i l b z
  have w := bound b
  rw [width] at w
  rcases Nat.lt_or_ge x (a+1) with e|e
  · exact ((o h).same same (Nat.lt_trans h e) e) l b z
  have r : x = a+1 := by omega
  subst x
  have u := left (by omega : i < a) b
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with g|g
  · subst j;exact False.elim (z ((same (Nat.lt_succ_self _)).mpr u))
  obtain ⟨b',k',q',e',f,y,v⟩ := o g l u (fun b'' => z ((same h).mpr b''))
  exact ⟨_,_,_,e',f,(same h).mpr y,fun v' => v (left (Nat.lt_trans f g) v')⟩

theorem uses (u : Uses (twig A a t) (a+1) a k q) : A k q a t := by
  obtain ⟨j,e,v⟩ := u
  have w := bound v
  rw [width] at w
  rw [show j = a+1 by omega] at v
  exact link.mp v

theorem covers (s : Same A B (a+1)) (z : (twig A a t) k q i (a+1))
    (e : B k q a j) : B k q i j := by
  rcases Nat.eq_or_lt_of_le (last.mp z).1 with v|v
  · rwa [v]
  exact (branch e v).mpr ((s (Nat.lt_succ_self _)).mp (left v z))

end twig

namespace Gate

variable (u : Gate A)

abbrev childTable := twig u.X u.a u.anchor

theorem child_low {k q} (z : u.X k q u.a u.anchor) :
    k < u.H ∨ k = u.H ∧ q < u.g :=
  u.root.right_low (Nat.le_refl _) ((u.clash.seam (Nat.le_refl _)).mp z)

theorem child_ok {k q i} (z : u.childTable k q i (u.a+1)) :
    u.G k q i u.m := by
  have v := (twig.last.mp z).2.2
  exact twig.covers (Plan.Gate_start u) z
    ((u.root.right_iff (Nat.le_refl _)).mp ((u.clash.seam (Nat.le_refl _)).mp v)).1

theorem child_allow (u : Gate A) (l : u.a < i) (b : i ≤ u.m) :
    Allows u.childTable u.X (u.a+1) i (u.a+1) := by
  intro k q j v z w
  rcases Nat.eq_or_lt_of_le b with e|e
  · subst i
    apply False.elim;apply w
    apply (u.clash.front (Nat.lt_succ_self _)).mpr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with h|h
    · subst j
      exact (u.clash.seam (Nat.le_refl _)).mp (twig.link.mp z)
    exact (u.root.left_iff h).mpr (((Plan.Gate_start u) (Nat.lt_succ_self _)).mp
      (twig.left h z))
  obtain ⟨t,k',q',h,g,p,m⟩ := u.generator e (Nat.lt_of_le_of_lt
    (Nat.le_of_lt_succ v) l) (u.child_ok z) (fun y => w ((u.clash.same e).mpr y))
  exact ⟨_,_,_,h,(u.clash.same e).mpr p,fun _ z' => m (u.child_ok z')⟩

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

end OneY.Normalization.Table
