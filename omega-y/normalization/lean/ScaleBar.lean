import ScaleGrade

/-!
Admissible intervals of a subtree. At a nonstatic threshold the children exactly at the threshold are also selected.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
inductive Bar
  | base
  | row (k : Addr)

variable {h h' : Bar}

def Bar.test (h : Bar) (A : Table) (i j : Nat) :=
  match h with
  | .base => True
  | .row k => A k i j

def Bar.cut (h : Bar) (A : Table) (i : Nat) (k : Addr) :=
  match h with
  | .base => True
  | .row K => K < k ∨ K = k ∧ ¬Static A i K

noncomputable def Bar.rate (h : Bar) (A : Table) (o : Nat → Nat) (_n i : Nat) :=
  match h with
  | .base => fee A o i
  | .row K => price A o i K

noncomputable def Bar.grade (h : Bar) (A : Table) (o : Nat → Nat) (n M i : Nat) :=
  Table.grade o n M i (h.rate A o n i)

def Bar.allowed (h : Bar) (A : Table) (i : Nat) :=
  match h with
  | .base => True
  | .row K => Loc A i K ∧ Admissible i K

def Bar.valid (h : Bar) (A : Table) (o : Nat → Nat) (_n i : Nat) :=
  match h with
  | .base => True
  | .row K => (Loc A i K ∧ Admissible i K) ∧ fee A o i < price A o i K

def Strong (A : Table) (i : Nat) (h : Bar) (j : Nat) :=
  ∃ k, A k i j ∧ h.cut A i k

def SelectedAt (A : Table) (i : Nat) (h : Bar) (t : Nat) :=
  ∃ j, Strong A i h j ∧ Contains A j t

/-- Any nonempty initial part of the selected subtrees can be used,
also when it ends inside its last subtree. -/
structure Zone (A : Table) (o : Nat → Nat) (n i : Nat) (h : Bar) (t : Nat) : Prop where
  valid : h.valid A o n i
  under : SelectedAt A i h t

def Clean (A : Table) (i : Nat) (h : Bar) (t : Nat) :=
  ∀ ⦃r d j⦄, i ≤ r → j+d ≤ t → (r = i → h.test A i (r+d)) → ¬Over A r d j

theorem SelectedAt.path (b : SelectedAt A i h t) : Touch A i t := by
  obtain ⟨j,⟨_,e,_⟩,rfl|m⟩ := b
  · exact touch e
  exact (touch e).trans m

theorem Strong.path (b : Strong A i h j) : Touch A i j := by
  obtain ⟨_,e,_⟩ := b
  exact touch e

theorem Strong.under (b : Strong A i h j) : SelectedAt A i h j := ⟨_,b,.inl rfl⟩

theorem SelectedAt.along (v : SelectedAt A i h t) (c : Contains A t j) : SelectedAt A i h j := by
  obtain ⟨b,u,w⟩ := v
  exact ⟨_,u,w.trans c⟩

theorem SelectedAt.at_child (v : SelectedAt A i h t) (w : Ordered A)
    (c : Child A i b) (u : b ≤ t) : Strong A i h b := by
  obtain ⟨j,⟨k,e,m⟩,g⟩ := v
  have y : b ≤ j := by
    by_contra z
    exact c.last (lt e) ((w.between g (by omega) u).to_touch (by omega))
  exact ⟨_,c.height w y e,m⟩

theorem SelectedAt.earlier (v : SelectedAt A i h t) (w : Ordered A)
    (l : i < j) (u : j ≤ t) : SelectedAt A i h j := by
  obtain ⟨b,c,g⟩ := (w.interval v.path l u).child
  exact ⟨b,v.at_child w c (Nat.le_trans g.le u),g⟩

theorem Zone.tree (v : Touch A i t) : Zone A o n i .base t := by
  obtain ⟨k,e⟩ := v
  exact ⟨trivial,Strong.under ⟨_,e,trivial⟩⟩

theorem Zone.path (f : Zone A o n i h t) : Touch A i t := f.under.path
theorem Zone.lt (f : Zone A o n i h t) : i < t := f.path.lt

theorem Zone.earlier (f : Zone A o n i h t) (w : Ordered A)
    (l : i < j) (u : j ≤ t) : Zone A o n i h j :=
  ⟨f.valid,f.under.earlier w l u⟩

theorem Zone.along (f : Zone A o n i h t) (c : Contains A t j) : Zone A o n i h j :=
  ⟨f.valid,f.under.along c⟩

theorem Bar.cut_mono (b : h.cut A i k) (g : k ≤ K) : h.cut A i K := by
  cases h with
  | base => trivial
  | row J =>
    change J < k ∨ J = k ∧ ¬Static A i J at b
    rcases g.eq_or_lt with rfl|g
    · exact b
    exact Or.inl ((b.elim LT.lt.le (fun e => e.1.le)).trans_lt g)

theorem Edge.strong (f : Edge A i j k) (v : Strong A i h j) : h.cut A i k := by
  obtain ⟨_,b,e⟩ := v
  exact Bar.cut_mono e (f.high b)

theorem Strong.row (g : Strong A i (.row k) j) (s : Loc A i k) : A k i j := by
  obtain ⟨K,b,e⟩ := g
  change k < K ∨ k = K ∧ _ at e
  exact lower b s (e.elim LT.lt.le (fun y => y.1.le))

theorem SelectedAt.tall (v : SelectedAt A i (.row K) t) (s : Static A i K) :
    TallAt A i K t := by
  obtain ⟨j,⟨k,b,e⟩,y⟩ := v
  change K < k ∨ K = k ∧ ¬Static A i K at e
  exact ⟨_,_,b,e.resolve_right (fun p => p.2 s),y⟩

theorem TallAt.under (v : TallAt A i K t) : SelectedAt A i (.row K) t := by
  obtain ⟨j,k,b,e,y⟩ := v
  exact ⟨_,⟨_,b,Or.inl e⟩,y⟩

theorem Clean.restrict (e : Clean A i h t) (l : j ≤ t) : Clean A i h j :=
  fun ⦃_ _ _⦄ u v => e u (Nat.le_trans v l)

theorem Clean.base (e : Clean A i .base t) : Clean A i h t :=
  fun ⦃_ _ _⦄ u v _ => e u v (fun _ => trivial)

theorem Clean.row_iff : Clean A i (.row K) t ↔ Passed A i K t := Iff.rfl

end Table

end OmegaY.Normalization.Scale
