import LowAfter

/-! # The shape of a saturated return after changing the background -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {x a d K r i k q : Nat} {f : Stretch}

local notation "H" => Stretch.shift a d
local notation "J" => Stretch.shift (f a) d

/-- At the second anchor the old maximum is still present, with its
original row root. All demands on or to the right of that anchor in
the lowered table are covered by moving the original lowered table. -/
structure Saturated (p : Peak A x K r a) (X : Table) (d : Nat) : Prop where
  left : A.n = x+1
  right : X.n = x+d+1
  active : Peak X (x+d) K r (a+d)
  link : X K r a (a+d)
  before : Same X A (a+1)
  slide : Slide A X a d x
  tail : ∀ {k q i}, a+d ≤ i → X k q i (x+d) → ¬(i = a+d ∧ k = K ∧ q = r) →
    Admit X (Stretch.shift a d) k q i ∧ p.down k (pull a d q) (pull a d i) x

namespace Saturated
variable {p : Peak A x K r a}

theorem positive (t : Saturated p X d) : 0 < d := by have := lt t.link;omega

theorem tail_after (t : Saturated p X d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (h : Slide B Y (f a) d (f x))
    (v : f (a+d) ≤ i) (z : Y k q i (f (x+d)))
    (ne : ¬ (i = f (a+d) ∧ k = K ∧ q = f r)) :
    Admit Y (J) k q i ∧ (b.peak p.left p).down k ((J).dn q) ((J).dn i) (f x) := by
  have ax := p.left
  have a' : a+1 ≤ x+d := by omega
  have e : (J).dn i < f x := by
    apply Stretch.shift_thin (f.strict ax)
    change i < push (f a) d (f x)
    rw [push_right _ (f.mono (Nat.le_of_lt ax)),← add_on l (Nat.le_of_lt ax)]
    exact lt z
  have j : f a ≤ (J).dn i := by
    rw [add_on l (Nat.le_refl _)] at v
    exact pull_after (by omega : f a ≤ i) d
  have u := c.peak a' t.active
  have w := (u.right_iff v).mpr ⟨z,ne⟩
  rw [b.after_peak ax p _ j,and_or_left]
  rcases (c.after_peak a' t.active u v).mp w with ⟨ad,g⟩|ex
  · left
    have di : a+d ≤ f.dn i := f.reflects (Nat.le_trans v (f.infl i))
    obtain ⟨s,e'⟩ := (t.active.right_iff di).mp g
    obtain ⟨d',o⟩ := t.tail di s e'
    have r' := (admit_square (c.packed.restrict (by rw [t.right];omega : x+d ≤ X.n))
      h l ax e (le z)).mp ⟨ad,d'⟩
    rw [commute_dn l,commute_dn l] at o
    exact ⟨r'.1,r'.2,o⟩
  · right
    have pair : PairRows B Y f a d K r a K r (a+d) :=
      .inr ⟨rfl,rfl,(push_base _ _).symm⟩
    exact (pair.extra l pre v).mp ex

theorem after (t : Saturated p X d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d) :
    Saturated (b.peak p.left p) Y d := by
  have ax := p.left
  have g : a+1 ≤ x+d := by omega
  have h := Rebase.transport_slide t.slide b c l pre gap t.positive ax
    (by rw [t.left];omega) (by rw [t.right];omega) t.before
  have fx := add_on l (Nat.le_of_lt ax) d
  have fa := add_on l (Nat.le_refl _) d
  refine ⟨b.end_eq ax t.left,?_,?_,?_,pre,h,?_⟩
  · rw [c.end_eq g t.right,fx]
  · rw [← fx,← fa];exact c.peak g t.active
  · rw [← fa];exact c.injects.apply t.link
  intro k q i
  rw [← fx,← fa]
  exact t.tail_after b c l pre h

end Saturated

end OneY.Normalization.Table
