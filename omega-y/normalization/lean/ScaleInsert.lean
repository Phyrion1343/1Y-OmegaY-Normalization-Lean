import ScaleSelect

/-!
Independent insertions, excision, and transport through a newly attached suffix.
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
def Free (B : Table) (m d : Nat) : Prop :=
  ∀ ⦃h i j⦄, m ≤ i → i < m+d → m+d ≤ j → ¬ B h i j

structure Ins (A B : Table) (m d : Nat) : Prop where
  size : m ≤ A.n
  width : B.n = A.n+d
  image : ∀ ⦃h i j⦄, j < A.n →
    (B (h.map (push m d)) (push m d i) (push m d j) ↔ A h i j)
  free : Free B m d

theorem push_pull (e : ξ ≤ i) : μ (π₀ i) = i := by
  rw [pull_right e,push_right (by omega : m ≤ i-d)];omega

theorem Free.out (p : Free B m d) (a : B h i (μ j)) :
    i < m ∨ ξ ≤ i := by
  rcases no_gap m d j with l|l
  · exact .inl ((lt a).trans l)
  by_contra! z
  exact p z.1 z.2 l a

theorem Free.undo (p : Free B m d) (a : B h i (μ j)) : μ (π₀ i) = i := by
  rcases p.out a with l|l
  · rw [pull_left l,push_left l]
  exact push_pull l

theorem Free.closed (p : Free B m d) : Closed B (μ) :=
  fun ⦃_ _ _⦄ v => ⟨_,(p.undo v).symm⟩

theorem Free.omit (p : Free B m d) (l : ξ ≤ B.n) :
    ∃ A, Ins A B m d := by
  refine ⟨p.closed.pick (pushMono _ _) (B.n-d),?_,?_,?_,p⟩
  · change m ≤ B.n-d;omega
  · change B.n = B.n-d+d;omega
  intro h i j a
  exact (and_iff_right a).symm

theorem Slide.before (q : A.Slide B m d n) (l : m ≤ n) : Same B A m := by
  intro h i j k
  have u : μ j = j := push_left k
  have b : i < m → (B h i j ↔ A h i j) := fun v => by
    nth_rw 1 [← u]
    exact q.early (k.trans_le l) v
  exact ⟨fun t => (b ((lt t).trans k)).mp t,fun t => (b ((lt t).trans k)).mpr t⟩

theorem Same.prefix_slide (pre : Same B A m) (d : ℕ) : A.Slide B m d m := by
  have t := take_same B m
  have z : Free (B.take m) m d := fun ⦃_ _ _⦄ _ _ v s => by have := (take_bit.mp s).1;omega
  have p : A.Slide (B.take m) m d m := by
    apply z.closed.span (pushMono m d)
    intro g i j l
    rw [push_left l,t l,pre l]
    constructor <;> intro s
    · have u := (pushMono m d).lt_iff_lt.mp ((lt s).trans_eq (push_left l).symm)
      have e := ((Addr.size_map (pushMono m d)).mp ((size s).trans ((pushMono m d) u))).trans l.le
      rwa [push_left (u.trans l),map_left ((Addr.map_valid (pushMono m d)).mp (valid s)) e] at s
    have u := (lt s).trans l
    rwa [push_left u,map_left (valid s) ((size s).trans u)]
  exact p.target t (fun _ y => (push_left y).trans_lt y)

namespace Ins
theorem slide (p : Ins A B m d) : Slide A B m d A.n :=
  p.free.closed.span (pushMono _ _) p.image

theorem same (p : Ins A B m d) : Same B A m := p.slide.before p.size

theorem rebase (p : Ins A B m d) : Rebase A B (μ) m := by
  refine ⟨p.size,p.width.trans (push_right p.size).symm,linear_shift _ _,p.slide,?_⟩
  intro j _ g i e
  have b := (p.free.undo e).trans_lt (lt e)
  exact ⟨_,p.slide.strict.lt_iff_lt.mp b,Group.pushPull _ _ _⟩

theorem of_rebase (p : Rebase A B (μ) m) : Ins A B m d := by
  refine ⟨p.size,p.width.trans (push_right p.size),fun ⦃_ _ _⦄ l => p.packed.base l,?_⟩
  intro g i j a b c e
  have j' : m ≤ j-d := by omega
  rw [show j = μ (j-d) by rw [push_right j']; omega] at e
  have z := p.early j' (Group.pushPull _ _ i) e (by rw [push_at]; omega)
  rw [pull_gap a b.le] at z
  omega

theorem id (a : m ≤ A.n) : Ins A A m 0 := by
  have e : push m 0 = _root_.id := by funext i;simp [push]
  refine ⟨a,rfl,?_,fun ⦃_ _ _⦄ _ _ => by omega⟩
  intro h i j _
  rw [e,Addr.map_id];rfl

theorem build (pre : Same B A m) (w : ξ ≤ B.n) (l : m ≤ A.n) :
    ∃ C, Ins A C m d ∧ Same C B (ξ) := by
  obtain ⟨C,h,t⟩ := Rebase.build (by rwa [push_at]) (pre.prefix_slide d) (linear_shift _ _) l
  rw [push_at] at t
  exact ⟨C,of_rebase h,t⟩

theorem trim (p : Ins A B m d) (l : m ≤ n) (w : n ≤ A.n) :
    Ins (A.take n) (B.take (n+d)) m d := by
  have t := of_rebase (p.rebase.trim l w)
  rwa [push_right l] at t

theorem cmp (p : Ins A B m d) (q : Ins C D m d) (a : Same B D (ξ))
    (b : Same A C n) (l : m ≤ n) : Same B D (n+d) := by
  rw [← push_right l]
  exact p.rebase.same_tail q.rebase (by rwa [push_at]) b l

end Ins

end Table

end OmegaY.Normalization.Scale
