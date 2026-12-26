import ScaleGap

/-!
Grouped column embeddings. At the final position of each group
the old addresses are mapped exactly. At all earlier positions the
condition of reaching the end of the group is imposed as well.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


structure Group (f : ℕ → ℕ) (i t : ℕ) : Prop where
  cap : t ≤ f i
  low : ∀ ⦃k⦄, k < i → f k < t

variable {f s : ℕ → ℕ} {i j k t r q x a z w m n d : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)

namespace Group
theorem last (e : StrictMono f) (i : ℕ) : Group f i (f i) :=
  ⟨le_rfl,fun ⦃_⦄ l => e l⟩

theorem unique (e : Group f i t) (g : Group f j t) : i = j :=
  le_antisymm (le_of_not_gt fun k => (e.low k).not_ge g.cap)
    (le_of_not_gt fun k => (g.low k).not_ge e.cap)

theorem comp (o : Group s t r) (p : Group f i t) (m : StrictMono s) :
    Group (s ∘ f) i r :=
  ⟨o.cap.trans (m.monotone p.cap),fun ⦃_⦄ l => o.low (p.low l)⟩

theorem pushPull (a d t : ℕ) : Group (push a d) (pull a d t) t :=
  ⟨pull_le_iff.mp le_rfl,fun ⦃_⦄ l => lt_of_not_ge fun k => l.not_ge (pull_le_iff.mpr k)⟩

theorem pull_eq (e : Group (push a d) i t) : pull a d t = i :=
  (pushPull a d t).unique e

theorem push_cases (e : Group (push a d) i t) :
    t = push a d i ∨ (i = a ∧ a ≤ t ∧ t < a+d) := by
  rw [← e.pull_eq]
  unfold pull push
  split_ifs <;> omega

theorem factor (e : Group (s ∘ f) i t) (m : StrictMono s) :
    ∃ r, Group f i r ∧ Group s r t := by
  let y := {r | r ≤ f i ∧ t ≤ s r}
  have u : y.Finite := (Set.finite_Iic (f i)).subset fun _ e => e.1
  have v : y.Nonempty := ⟨_,le_refl (f i),e.cap⟩
  obtain ⟨r,⟨k,a⟩,l⟩ := u.exists_minimalFor id y v
  refine ⟨r,⟨k,fun ⦃j⦄ g => m.lt_iff_lt.mp ((e.low g).trans_le a)⟩,a,?_⟩
  intro j g
  exact lt_of_not_ge (fun z => g.not_ge (l ⟨g.le.trans k,z⟩ g.le))

end Group

namespace Table
variable {A B C : Table} {h g u v P : Addr}

/-- The threshold can get to this group end, including the trivial path. -/
def Foot (A : Table) (h : Addr) (t i : ℕ) : Prop :=
  (t = i ∧ Loc A i h) ∨ A h t i

theorem Foot.self (e : Loc A i h) : A.Foot h i i := .inl ⟨rfl,e⟩
theorem Foot.arrive (e : A.Foot h t i) : Loc A i h := e.elim And.right dest
theorem Foot.start (e : A.Foot h t i) : Loc A t h := by
  rcases e with ⟨rfl,l⟩|l
  · exact l
  exact loc l

theorem Foot.depart (e : A.Foot h t i) (r : A g i j) (l : h ≤ g) : A h t j := by
  rcases e with ⟨rfl,s⟩|s
  · exact lower r s l
  exact trans s r l

theorem Foot.stem (e : A h t j) (r : A g i j) (y : t ≤ i) (l : h ≤ g) :
    A.Foot h t i := by
  rcases y.eq_or_lt with rfl|z
  · exact .self (loc e)
  exact .inr ((branch r z l).mp e)

theorem Foot.le (e : A.Foot h t i) : t ≤ i :=
  e.elim (fun s => s.1.le) (fun s => (lt s).le)

theorem Foot.trans (e : A.Foot h t i) (r : A.Foot h i j) : A.Foot h t j := by
  rcases r with ⟨rfl,l⟩|s
  · exact e
  exact .inr (e.depart s le_rfl)

def Covered (A : Table) (f : ℕ → ℕ) (i j : ℕ) (g : Addr) : Prop :=
  ∃ h, A h i j ∧ g ≤ h.map f

structure Span (A B : Table) (f : ℕ → ℕ) (n : ℕ) : Prop where
  strict : StrictMono f
  carry : ∀ {h i j}, j < n → A h i j → B (h.map f) (f i) (f j)
  back : ∀ {g i t j}, j < n → i < j → Group f i t → B g t (f j) →
    B.Foot g t (f i) ∧ A.Covered f i j g
  round : ∀ {i}, i < n → Rounding A B f i

namespace Span
theorem member (p : Span A B f n) (l : j < n) (e : i < j) (o : Group f i t) :
    B g t (f j) ↔ B.Foot g t (f i) ∧ A.Covered f i j g := by
  refine ⟨p.back l e o,?_⟩
  rintro ⟨b,h,x,u⟩
  exact b.depart (p.carry l x) u

theorem project (p : Span A B f n) (l : j < n) (e : i < j) (o : Group f i t)
    (r : Round f g h) (y : B g t (f j)) : B.Foot g t (f i) ∧ A h i j := by
  obtain ⟨b,a,q,c⟩ := p.back l e o y
  obtain ⟨u,z,b'⟩ := p.round (e.trans l) b.arrive
  rw [r.unique b']
  exact ⟨b,lower q z ((b'.iff_le p.strict (valid q)).mp c)⟩

theorem reflect (p : Span A B f n) (l : j < n) (r : B (h.map f) (f i) (f j)) :
    A h i j := by
  have e := p.strict.lt_iff_lt.mp (lt r)
  have v := (Addr.map_valid p.strict).mp (valid r)
  exact (p.project l e (.last p.strict i) (.same p.strict v) r).2

theorem base (p : Span A B f n) (l : j < n) : B (h.map f) (f i) (f j) ↔ A h i j :=
  ⟨p.reflect l,p.carry l⟩

theorem restrict (p : Span A B f n) (l : m ≤ n) : Span A B f m :=
  ⟨p.strict,fun y => p.carry (y.trans_le l),fun y => p.back (y.trans_le l),
    fun y => p.round (y.trans_le l)⟩
end Span

end Table

end OmegaY.Normalization.Scale
