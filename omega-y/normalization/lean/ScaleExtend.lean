import ScaleSpan

/-!
Checking only the final parent is enough for all ancestors. This
extension principle is used for the physical copy with a mixture of
transported and filled legs.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {f s : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
def Predecessor (A : Table) (f : ℕ → ℕ) (j t : ℕ) (g : Addr) : Prop :=
  ∃ i, t ≤ f i ∧ A.Covered f i j g

namespace Span

theorem round_tail (p : Span A B f j)
    (back : ∀ {g i t}, i < j → Group f i t → B g t (f j) →
      B.Foot g t (f i) ∧ A.Covered f i j g)
    (direc : ∀ {t}, t < f j → ∃ i, i < j ∧ Group f i t) :
    Rounding A B f j := by
  apply Rounding.of_real p.strict
  intro b u
  obtain ⟨i,ij,e⟩ := direc (lt u)
  obtain ⟨w,h,y,d⟩ := back ij e u
  obtain ⟨c,l,v,z⟩ := (p.round ij).iff_le p.strict w.arrive (valid y) d
  exact ⟨c,dest (lower y l z),v⟩

theorem grow (p : Span A B f j)
    (carry : ∀ {h i}, A h i j → B (h.map f) (f i) (f j))
    (back : ∀ {g i t}, i < j → Group f i t → B g t (f j) →
      B.Foot g t (f i) ∧ A.Covered f i j g)
    (d : ∀ {t}, t < f j → ∃ i, i < j ∧ Group f i t) :
    Span A B f (j+1) := by
  refine ⟨p.strict,?_,?_,?_⟩
  · intro h i k l e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|y
    · exact carry e
    exact p.carry y e
  · intro h i t k l e a v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|y
    · exact back e a v
    exact p.back y e a v
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|y
  · exact p.round_tail back d
  exact p.round y

theorem parent_back (p : Span A B f j)
    (carry : ∀ {h i}, A h i j → B (h.map f) (f i) (f j))
    (e : Group f i t) (v : B g t (f j)) (u : A.Predecessor f j t g) :
    B.Foot g t (f i) ∧ A.Covered f i j g := by
  obtain ⟨m,l,h,a,b⟩ := u
  have im : i ≤ m := le_of_not_gt fun z => (e.low z).not_ge l
  rcases im.eq_or_lt with rfl|k
  · exact ⟨Foot.stem v (carry a) l b,h,a,b⟩
  have w := (branch (carry a) (e.cap.trans_lt (p.strict k)) b).mp v
  obtain ⟨r,x,c,n⟩ := p.back (lt a) k e w
  obtain ⟨s,y,z⟩ := p.round (k.trans (lt a)) r.arrive
  have sx := (z.iff_le p.strict (valid c)).mp n
  have sh := (z.iff_le p.strict (valid a)).mp b
  exact ⟨r,s,trans (lower c y sx) a sh,z.cap⟩

theorem advance (p : Span A B (μ) j) (l : a < j)
    (carry : ∀ {h i}, A h i j → B (h.map (μ)) (μ i) (μ j))
    (parent : ∀ {g t}, B g t (μ j) → A.Predecessor (μ) j t g) :
    Span A B (μ) (j+1) := by
  refine p.grow carry (fun _ e b => p.parent_back carry e b (parent b)) ?_
  intro t e
  refine ⟨π₀ t,?_,Group.pushPull a d t⟩
  rw [push_right l.le] at e
  unfold pull
  split <;> omega

end Span

namespace Anchor
theorem early (e : Anchor A B a d) (l : j ≤ a) (r : i < j) :
    B h i (μ j) ↔ A h i j := by
  rcases l.eq_or_lt with rfl|k
  · rw [push_at]
    exact (e.root r).symm
  rw [push_left k]
  exact (e.before k).symm

theorem start (e : Anchor A B a d) : Span A B (μ) (a+1) := by
  refine ⟨pushMono _ _,?_,?_,?_⟩
  · intro h i j l s
    have r := Nat.le_of_lt_succ l
    have f := (lt s).trans_le r
    rw [map_left (valid s) ((size s).trans f),push_left f]
    exact (e.early r (lt s)).mpr s
  · intro g i t j l f r b
    have u := Nat.le_of_lt_succ l
    have k := f.trans_le u
    have z := r.cap
    rw [push_left k] at z
    have eq : i = t := z.eq_or_lt.elim Eq.symm fun q =>
      False.elim ((r.low q).ne (push_left (q.trans k)))
    subst t
    have s := (e.early u f).mp b
    rw [push_left k]
    exact ⟨Foot.self (loc b),g,s,(map_left (valid s) ((size s).trans k)).ge⟩
  intro j l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|k
  · exact e.round
  intro h g
  rw [push_left k] at g
  have y := Round.same (pushMono a d) g.valid
  rw [map_left g.valid (g.size.trans k)] at y
  exact ⟨h,(e.before.loc k).mpr g,y⟩
end Anchor

abbrev Slide (A B : Table) (a d n : ℕ) := Span A B (push a d) n

theorem slide_of_parent (e : Anchor A B a d)
    (carry : ∀ {h i j}, j < n → A h i j → B (h.map (μ)) (μ i) (μ j))
    (parent : ∀ {g t j}, a < j → j < n → B g t (μ j) → A.Predecessor (μ) j t g) :
    Slide A B a d n := by
  induction n with
  | zero => exact e.start.restrict (Nat.zero_le _)
  | succ n ih =>
    rcases lt_or_ge a n with l|l
    · exact (ih (fun y => carry (Nat.lt_succ_of_lt y))
        (fun t y => parent t (Nat.lt_succ_of_lt y))).advance l
          (carry (Nat.lt_succ_self _)) (parent l (Nat.lt_succ_self _))
    exact e.start.restrict (Nat.succ_le_succ l)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.slide_of_parent
