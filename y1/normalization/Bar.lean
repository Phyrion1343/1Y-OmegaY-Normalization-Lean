import Fee

/-! # Subtree intervals, thresholds and admitted children -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

/-- `base` considers the whole subtree. A row specifies a threshold
on the direct children, with equality admitted only for a nonstatic row. -/
inductive Bar
  | base
  | row (k r : Nat)

variable {h h' : Bar}

def Bar.test (h : Bar) (A : Table) (i j : Nat) :=
  match h with
  | .base => True
  | .row k q => A k q i j

def Bar.cut (h : Bar) (A : Table) (i k q : Nat) :=
  match h with
  | .base => True
  | .row K r => K < k ∨ K = k ∧ (r < q ∨ r = q ∧ HighAt A r K i)

noncomputable def Bar.rate (h : Bar) (A : Table) (o : Nat → Nat) (n i : Nat) :=
  match h with
  | .base => fee A o n i
  | .row K r => price o n K r

noncomputable def Bar.grade (h : Bar) (A : Table) (o : Nat → Nat) (n M i : Nat) :=
  Table.grade o n M i (h.rate A o n i)

def Bar.valid (h : Bar) (A : Table) (o : Nat → Nat) (n i : Nat) :=
  match h with
  | .base => True
  | .row K r => RowAt A i K r ∧ fee A o n i < price o n K r

def Strong (A : Table) (i : Nat) (h : Bar) (j : Nat) :=
  ∃ k q, A k q i j ∧ h.cut A i k q

def SelectedAt (A : Table) (i : Nat) (h : Bar) (t : Nat) :=
  ∃ j, Strong A i h j ∧ Contains A j t

/-- Any nonempty initial part of the selected subtrees can be used,
also when it ends inside its last subtree. -/
structure Span (A : Table) (o : Nat → Nat) (n i : Nat) (h : Bar) (t : Nat) : Prop where
  valid : h.valid A o n i
  under : SelectedAt A i h t

def Clean (A : Table) (i : Nat) (h : Bar) (t : Nat) :=
  ∀ ⦃r d j⦄, i ≤ r → j+d ≤ t → (r = i → h.test A i (r+d)) → ¬Over A r d j

theorem SelectedAt.path (b : SelectedAt A i h t) : Touch A i t := by
  obtain ⟨j,⟨_,_,e,_⟩,rfl|m⟩ := b
  · exact touch e
  exact (touch e).trans m

theorem Strong.path (b : Strong A i h j) : Touch A i j := by
  obtain ⟨_,_,e,_⟩ := b
  exact touch e

theorem Strong.under (b : Strong A i h j) : SelectedAt A i h j := ⟨_,b,.inl rfl⟩

theorem SelectedAt.along (v : SelectedAt A i h t) (c : Contains A t j) : SelectedAt A i h j := by
  obtain ⟨b,u,w⟩ := v
  exact ⟨_,u,w.trans c⟩

theorem SelectedAt.at_child (v : SelectedAt A i h t) (w : Ordered A)
    (c : Child A i b) (u : b ≤ t) : Strong A i h b := by
  obtain ⟨j,⟨k,q,e,m⟩,g⟩ := v
  have y : b ≤ j := by
    by_contra z
    exact c.last (lt e) ((w.between g (by omega) u).to_touch (by omega))
  exact ⟨_,_,c.height w y e,m⟩

theorem SelectedAt.earlier (v : SelectedAt A i h t) (w : Ordered A)
    (l : i < j) (u : j ≤ t) : SelectedAt A i h j := by
  obtain ⟨b,c,g⟩ := (w.interval v.path l u).child
  exact ⟨b,v.at_child w c (Nat.le_trans g.le u),g⟩

theorem Span.tree (v : Touch A i t) : Span A o n i .base t := by
  obtain ⟨k,q,e⟩ := v
  exact ⟨trivial,Strong.under ⟨_,_,e,trivial⟩⟩

theorem Span.path (f : Span A o n i h t) : Touch A i t := f.under.path
theorem Span.lt (f : Span A o n i h t) : i < t := f.path.lt

theorem Span.earlier (f : Span A o n i h t) (w : Ordered A)
    (l : i < j) (u : j ≤ t) : Span A o n i h j :=
  ⟨f.valid,f.under.earlier w l u⟩

theorem Span.along (f : Span A o n i h t) (c : Contains A t j) : Span A o n i h j :=
  ⟨f.valid,f.under.along c⟩


theorem Bar.cut_mono (b : h.cut A i k q) (g : k < K ∨ k = K ∧ q ≤ r) :
    h.cut A i K r := by
  cases h with
  | base => trivial
  | row j a =>
    change j < k ∨ j = k ∧ (a < q ∨ a = q ∧ HighAt A a j i) at b
    change j < K ∨ j = K ∧ (a < r ∨ a = r ∧ HighAt A a j i)
    by_cases y : HighAt A a j i
    · simp only [y,and_true]; omega
    simp only [y,and_false,or_false] at *; omega

theorem Edge.strong (f : Edge A i j k q) (v : Strong A i h j) : h.cut A i k q := by
  obtain ⟨_,_,b,e⟩ := v
  exact Bar.cut_mono e (f.high b)

theorem Strong.row (g : Strong A i (.row k q) j) (s : RowAt A i k q) : A k q i j := by
  obtain ⟨K,r,b,e⟩ := g
  change k < K ∨ k = K ∧ (q < r ∨ q = r ∧ _) at e
  exact s.down b (by omega)

theorem SelectedAt.tall (v : SelectedAt A i (.row K r) t) (s : Static A i K r) :
    TallAt A i K r t := by
  obtain ⟨j,⟨k,q,b,e⟩,y⟩ := v
  change K < k ∨ K = k ∧ (r < q ∨ r = q ∧ HighAt A r K i) at e
  exact ⟨_,_,_,b,e.imp_right (fun h => ⟨h.1,h.2.resolve_right (fun p => s p.2)⟩),y⟩

theorem TallAt.under (v : TallAt A i K r t) : SelectedAt A i (.row K r) t := by
  obtain ⟨j,k,q,b,e,y⟩ := v
  exact ⟨_,⟨_,_,b,e.imp_right (fun h => ⟨h.1,.inl h.2⟩)⟩,y⟩

theorem Clean.restrict (e : Clean A i h t) (l : j ≤ t) : Clean A i h j :=
  fun ⦃_ _ _⦄ u v => e u (Nat.le_trans v l)

theorem Clean.base (e : Clean A i .base t) : Clean A i h t :=
  fun ⦃_ _ _⦄ u v _ => e u v (fun _ => trivial)

theorem Clean.row_iff : Clean A i (.row K r) t ↔ Passed A i K r t := Iff.rfl

end OneY.Normalization.Table
