import ScaleInsert

/-!
Removing unused intervals commutes with a decrement and with moving the remaining columns.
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
def Restricts (A B : Table) (f : ℕ → ℕ) : Prop := ∀ n, A.Span B f n

theorem Restricts.refl (A : Table) : Restricts A A id := Span.id A

namespace Ins
theorem rel (p : Ins A B m d) : B (h.map (μ)) (μ i) (μ j) ↔ A h i j := by
  by_cases t : j < A.n
  · exact p.image t
  exact iff_of_false (fun e => t (p.rebase.below (bound e))) (fun e => t (bound e))

theorem restricts (p : Ins A B m d) : Restricts A B (μ) :=
  fun _ => p.free.closed.span (pushMono _ _) (fun ⦃_ _ _⦄ _ => p.rel)

theorem old (p : Ins A B m d) (z : B h i (μ j)) :
    ∃ g : Addr, ∃ k, h = g.map (μ) ∧ i = μ k ∧ A g k j := by
  obtain ⟨g,k,rfl,rfl⟩ := p.free.closed.old z
  exact ⟨g,k,rfl,rfl,p.rel.mp z⟩

theorem peak (h : Ins A B m d) (l : m ≤ x) (p : Peak A x P y) :
    Peak B (x+d) (P.map (μ)) (μ y) := by
  have z := h.rebase.peak l p
  rwa [push_right l] at z

theorem blank (h : Ins A B m d) (l : m ≤ x) (p : Blank A x) : Blank B (x+d) := by
  rw [← push_right l]
  exact h.rebase.blank l p

theorem down (h : Ins A B m d) (l : m ≤ x) (p : Peak A x P y) :
    Ins p.down (h.peak l p).down m d := by
  have z := h.peak l p
  refine ⟨by rw [p.down_n]; omega,by rw [p.down_n,z.down_n]; omega,?_,?_⟩
  · intro g i j t
    rw [p.down_n] at t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with e|a
    · subst j
      have im : B (g.map (μ)) (μ i) (x+d) ↔ A g i x := by
        rw [← push_right l]; exact h.rel
      rw [push_right l]
      rcases lt_or_ge i y with u|u
      · rw [z.left_iff (h.slide.strict u),p.left_iff u]
        exact h.rel
      rw [z.right_iff (h.slide.strict.monotone u),p.right_iff u,im,(shiftMono m d).lt_iff_lt]
    have u := h.slide.strict a
    rw [push_right l] at u
    rw [z.down_same u,p.down_same a]
    exact h.rel
  intro k i j a b c e
  have t := bound e
  rw [z.down_n] at t
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with r|r
  · subst j
    rcases lt_or_ge i (μ y) with u|u
    · have w := no_gap m d y
      exact h.free a b (by omega) ((z.left_iff u).mp e)
    exact h.free a b c ((z.right_iff u).mp e).1
  exact h.free a b c ((z.down_same r).mp e)

end Ins

theorem cut_slide (a : Restricts A B f) (b : Restricts V W s)
    (t : Slide B W z e n) (size : ∀ j, j < x → f j < n)
    (square : ∀ i, s (push y d i) = push z e (f i)) : Slide A V y d x := by
  have p := (a x).join t size
  rw [show push z e ∘ f = s ∘ push y d from funext (fun i => (square i).symm)] at p
  exact (b (push y d x)).cancel_right p (fun _ l => pushMono _ _ l)

theorem slide_free_after (t : Slide B W y d n) (a : Free B m e) (l : y < m)
    (b : W.n ≤ n+d) : Free W (m+d) e := by
  intro k i j u v s z
  have r := bound z
  have c : m ≤ i-d := by omega
  have h : y < j-d := by omega
  have ii : i = push y d (i-d) := by rw [push_right (by omega : y ≤ i-d)];omega
  have jj : j = push y d (j-d) := by rw [push_right h.le];omega
  have w := lt z
  rw [ii,jj] at z
  obtain ⟨_,g,p,_⟩ := t.back (by omega : j-d < n) (by omega)
    (Group.last t.strict (i-d)) z
  exact a c (by omega) (by omega) p

end Table

end OmegaY.Normalization.Scale
