import ScaleInterleave

/-!
Finite multi-scale tables. A bit is an ancestor relation at ONE
available address of its source column. Thus truncation is restriction
of a predicate, with no rounding convention needed at limit heights.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


abbrev Bits := Addr → ℕ → ℕ → Prop
abbrev Column := Addr → ℕ → Prop
def col (A : Bits) (j : ℕ) : Column := fun h i => A h i j

def Free (A : Bits) (i : ℕ) (h : Addr) : Prop :=
  ∃ P d, h = Addr.tip P i d ∧ (P = .sky ∨ A P P.q i)

structure Loc (A : Bits) (i : ℕ) (h : Addr) : Prop where
  valid : h.Valid
  atCol : A h h.q i ∨ Free A i h

def Finitely (U : Column) : Prop := {h | ∃ i, U h i}.Finite

/-- Reverse lexicographic comparison of the initial segments before i. -/
def Dom (U V : Column) (i : ℕ) : Prop :=
  ∀ ⦃r h⦄, r < i → U h r → ¬ V h r →
    ∃ s g, r < s ∧ s < i ∧ V g s ∧ ¬ U g s

structure Fits (A : Bits) (x : ℕ) (U : Column) : Prop where
  shape : ∀ ⦃h i⦄, U h i → Loc A i h ∧ i < x
  branch : ∀ ⦃h i g t⦄, U h i → t < i → g ≤ h → (U g t ↔ A g t i)
  lower : ∀ ⦃h i g⦄, U h i → Loc A i g → g ≤ h → U g i
  finite : Finitely U
  localOrder : ∀ ⦃h i⦄, U h i → Dom U (col A i) i

structure Table where
  n : ℕ
  bit : Bits
  width : ∀ ⦃h i j⦄, bit h i j → j < n
  fits : ∀ j, Fits bit j (col bit j)

namespace Table
instance : CoeFun Table (fun _ => Bits) := ⟨Table.bit⟩

variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

def Ordered (A : Table) : Prop :=
  ∀ ⦃i j⦄, i < j → Dom (col A j) (col A i) i

theorem bound (s : A h i j) : j < A.n := A.width s
theorem lt (s : A h i j) : i < j := ((A.fits j).shape s).2
theorem loc (s : A h i j) : Loc A i h := ((A.fits j).shape s).1
theorem valid (s : A h i j) : h.Valid := (loc s).valid
theorem finite (A : Table) (j : ℕ) : Finitely (col A j) := (A.fits j).finite
theorem order (s : A h i j) : Dom (col A j) (col A i) i := (A.fits j).localOrder s
theorem branch (s : A h i j) (l : t < i) (e : g ≤ h) :
    A g t j ↔ A g t i := (A.fits j).branch s l e
theorem lower (s : A h i j) (u : Loc A i g) (l : g ≤ h) : A g i j :=
  (A.fits j).lower s u l

theorem trans (v : A h i j) (s : A g j t) (l : h ≤ g := by exact le_rfl) : A h i t :=
  (branch s (lt v) l).mpr v

theorem le (s : A h i j) : h.q ≤ i := by
  rcases (loc s).atCol with y|⟨P,d,e,_⟩
  · exact (lt y).le
  simp [e]

theorem source (s : A h i j) (l : h.q < i) : A h h.q i := by
  rcases (loc s).atCol with y|⟨P,d,e,_⟩
  · exact y
  simp [e] at l

theorem root (s : A h i j) : A h h.q j := by
  rcases (le s).eq_or_lt with eq|l
  · rwa [eq]
  exact trans (source s l) s

theorem localize (s : A h i j) (q : g.q ≤ i) (l : g ≤ h) :
    Loc A i g ↔ A g g.q j := by
  rcases q.eq_or_lt with e|e
  · nth_rw 1 [e]
    exact ⟨fun v => lower s v l,loc⟩
  rw [branch s e l]
  refine ⟨fun v => ?_,fun v => ⟨valid v,.inl v⟩⟩
  rcases v.atCol with y|⟨P,d,r,_⟩
  · exact y
  simp [r] at e

@[ext] theorem ext (w : A.n = B.n)
    (h : ∀ {a i j}, j < A.n → (A a i j ↔ B a i j)) : A = B := by
  have e : A.bit = B.bit := by
    funext k i j
    apply propext
    exact ⟨fun g => (h (bound g)).mp g,fun g => (h (w.symm ▸ bound g)).mpr g⟩
  cases A; cases B; congr

def Same (A B : Table) (m : ℕ) : Prop :=
  ∀ ⦃h i j⦄, j < m → (A h i j ↔ B h i j)

namespace Same
theorem refl (A : Table) (m : ℕ) : Same A A m := fun ⦃_ _ _⦄ _ => Iff.rfl
theorem symm (h : Same A B m) : Same B A m := fun ⦃_ _ _⦄ l => (h l).symm
theorem trans (h : Same A B m) (g : Same B C m) : Same A C m :=
  fun ⦃_ _ _⦄ l => (h l).trans (g l)
theorem restrict (h : Same A B m) (l : x ≤ m) : Same A B x :=
  fun ⦃_ _ _⦄ e => h (Nat.lt_of_lt_of_le e l)
theorem eq (h : Same A B m) (a : A.n = m) (b : B.n = m) : A = B :=
  ext (a.trans b.symm) (fun l => h (a ▸ l))
end Same

end Table

variable {A B : Table} {h g P : Addr} {i j m d : ℕ}

theorem Loc.root (l : Loc A i h) : h.q ≤ i := by
  rcases l.atCol with v|⟨P,d,e,_⟩
  · exact (Table.lt v).le
  simp [e]

theorem Loc.source (l : Loc A i h) (t : h.q < i) : A h h.q i := by
  rcases l.atCol with v|⟨P,d,e,_⟩
  · exact v
  simp [e] at t

theorem Loc.free (l : Loc A i h) (t : h.q = i) : Free A i h :=
  l.atCol.resolve_left (fun e => t.not_lt (Table.lt e))

theorem Loc.pos (l : Loc A i h) : h ≠ .sky := by
  intro e
  rcases l.atCol with v|⟨P,d,r,_⟩
  · obtain ⟨P,d,k,_⟩ := (Table.loc v).free rfl
    simp [e] at k
  simp [e] at r

theorem Loc.size (l : Loc A i h) : h.size ≤ i+1 := by
  rw [Addr.size_eq l.pos]
  exact Nat.succ_le_succ l.root

theorem Table.pos (l : A h i j) : h ≠ .sky := (Table.loc l).pos
theorem Table.size (l : A h i j) : h.size ≤ i+1 := (Table.loc l).size

theorem Loc.head (i d : ℕ) (A : Bits) : Loc A i (.tip .sky i d) :=
  ⟨⟨trivial,Nat.zero_le _,trivial⟩,.inr ⟨.sky,d,rfl,.inl rfl⟩⟩

theorem Loc.after (v : A h h.q i) (p : h.permits d) : Loc A i (.tip h i d) := by
  have z : h.size ≤ i := (Addr.size_eq (Table.pos v)).trans_le (Table.lt v)
  exact ⟨⟨Table.valid v,z,p⟩,.inr ⟨h,d,rfl,.inr v⟩⟩

theorem Loc.of_bit (v : A h h.q i) : Loc A i h := ⟨Table.valid v,.inl v⟩

end OmegaY.Normalization.Scale
