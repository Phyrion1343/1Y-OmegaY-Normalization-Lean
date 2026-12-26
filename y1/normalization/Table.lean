import Band

/-!
# Finite row-root tables

A(k,q,i,j) means that i is a strict ancestor of j in extraction
layer k, on the row with component root q. No physical row number
occurs. Non-numeric intermediate tables are allowed. The axioms say
that a column consists of ancestor paths closed under row refinement.
-/
namespace OneY.Normalization
set_option autoImplicit false
set_option maxHeartbeats 900000

abbrev Bits := Nat → Nat → Nat → Nat → Prop
abbrev Column := Nat → Nat → Nat → Prop
def col (A : Bits) (j : Nat) : Column := fun k q i => A k q i j

/-- Conditions on one column relative to the preceding columns. -/
structure Fits (A : Bits) (x : Nat) (U : Column) : Prop where
  shape : ∀ {k q i}, U k q i → q ≤ i ∧ i < x
  source : ∀ {k q i}, U k q i → q < i → A k q q i
  prior : ∀ {k q g}, U k q q → U k g g → q < g → A k q q g
  branch : ∀ {k q i j}, U k q j → i < j → (U k q i ↔ A k q i j)
  refine : ∀ {k p q i}, U k q i → A k p p q → U k p i
  layer : ∀ {k K q i}, U K q i → k < K → U k i i
  finite : ∃ m, ∀ {k q i}, U k q i → k < m

structure Table where
  n : Nat
  bit : Bits
  width : ∀ {k q i j}, bit k q i j → j < n
  fits : ∀ j, Fits bit j (col bit j)

namespace Table
instance : CoeFun Table (fun _ => Bits) := ⟨Table.bit⟩

variable {A B C : Table} {k K q p i j t x m : Nat}

theorem le (a : A k q i j) : q ≤ i := ((A.fits j).shape a).1
theorem lt (a : A k q i j) : i < j := ((A.fits j).shape a).2
theorem bound (a : A k q i j) : j < A.n := A.width a
theorem source (a : A k q i j) (l : q < i) : A k q q i := (A.fits j).source a l
theorem prior (a : A k q q j) (b : A k i i j) (l : q < i) : A k q q i :=
  (A.fits j).prior a b l
theorem branch (a : A k q i j) (l : t < i) : A k q t j ↔ A k q t i := (A.fits j).branch a l
theorem refine (a : A k q i j) (b : A k p p q) : A k p i j := (A.fits j).refine a b
theorem layer (a : A K q i j) (l : k < K) : A k i i j := (A.fits j).layer a l

theorem trans (a : A k q i j) (b : A k q j t) : A k q i t := (branch b (lt a)).mpr a
theorem root (a : A k q i j) : A k q q j := by
  rcases Nat.eq_or_lt_of_le (le a) with rfl|l
  · exact a
  · exact trans (source a l) a

theorem finite (A : Table) : ∃ m, ∀ {k q i j}, A k q i j → k < m := by
  suffices ∀ n, ∃ m, ∀ {k q i j}, j < n → A k q i j → k < m by
    obtain ⟨m,h⟩ := this A.n
    exact ⟨m,fun e => h (bound e) e⟩
  intro n
  induction n with
  | zero => exact ⟨0,fun h => by omega⟩
  | succ j ih =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨m',h'⟩ := (A.fits j).finite
    refine ⟨max m m',?_⟩
    intro k q i t l e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
    · exact Nat.lt_of_lt_of_le (h' e) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (h lt e) (Nat.le_max_left _ _)

@[ext] theorem ext (w : A.n = B.n)
    (h : ∀ {k q i j}, j < A.n → (A k q i j ↔ B k q i j)) : A = B := by
  have e : A.bit = B.bit := by
    funext k q i j
    apply propext
    exact ⟨fun g => (h (bound g)).mp g,fun g => (h (w.symm ▸ bound g)).mpr g⟩
  cases A; cases B; congr

def take (A : Table) (m : Nat) : Table where
  n := min m A.n
  bit := fun k q i j => j < m ∧ A k q i j
  width := fun h => Nat.lt_min.mpr ⟨h.1,bound h.2⟩
  fits := by
    intro j
    obtain ⟨u,hu⟩ := (A.fits j).finite
    refine ⟨fun a => (A.fits j).shape a.2,?_,?_,?_,?_,?_,u,fun a => hu a.2⟩
    · exact fun a l => ⟨Nat.lt_trans (lt a.2) a.1,source a.2 l⟩
    · exact fun a b l => ⟨Nat.lt_trans (lt b.2) b.1,prior a.2 b.2 l⟩
    · intro k q i t a l
      exact ⟨fun g => ⟨Nat.lt_trans (lt a.2) a.1,(branch a.2 l).mp g.2⟩,
        fun g => ⟨a.1,(branch a.2 l).mpr g.2⟩⟩
    · exact fun a b => ⟨a.1,refine a.2 b.2⟩
    · exact fun a l => ⟨a.1,layer a.2 l⟩

@[simp] theorem take_bit : A.take m k q i j ↔ j < m ∧ A k q i j := Iff.rfl
@[simp] theorem take_n (A : Table) (m : Nat) : (A.take m).n = min m A.n := rfl

def Same (A B : Table) (m : Nat) : Prop :=
  ∀ ⦃k q i j⦄, j < m → (A k q i j ↔ B k q i j)

namespace Same
theorem refl (A : Table) (m : Nat) : Same A A m := fun ⦃_ _ _ _⦄ _ => Iff.rfl
theorem symm (h : Same A B m) : Same B A m := fun ⦃_ _ _ _⦄ l => (h l).symm
theorem trans (h : Same A B m) (g : Same B C m) : Same A C m :=
  fun ⦃_ _ _ _⦄ l => (h l).trans (g l)
theorem restrict (h : Same A B m) (l : x ≤ m) : Same A B x := fun ⦃_ _ _ _⦄ e => h (Nat.lt_of_lt_of_le e l)
theorem eq (h : Same A B m) (a : A.n = m) (b : B.n = m) : A = B :=
  ext (a.trans b.symm) (fun l => h (a ▸ l))
end Same

theorem take_same (A : Table) (m : Nat) : Same (A.take m) A m :=
  fun ⦃_ _ _ _⦄ l => and_iff_right l

theorem take_eq (h : Same A B m) (ha : m ≤ A.n) (hb : B.n = m) : A.take m = B :=
  ((take_same A m).trans h).eq (Nat.min_eq_left ha) hb

theorem take_long (h : A.n ≤ m) : A.take m = A :=
  ((take_same A m).restrict h).eq (Nat.min_eq_right h) rfl

theorem take_take (A : Table) (h : m ≤ x) : (A.take x).take m = A.take m := by
  apply ext
  · simp only [take_n,← Nat.min_assoc,Nat.min_eq_left h]
  · intro k q i j l
    simp only [take_bit]
    have : j < m := Nat.lt_of_lt_of_le l (Nat.min_le_left _ _)
    simp [this,Nat.lt_of_lt_of_le this h]

def put (A : Table) (x : Nat) (U : Column) (h : Fits A.bit x U) : Table where
  n := x+1
  bit := fun k q i j => if j = x then U k q i else j < x ∧ A k q i j
  width := by
    intro k q i j e
    split at e
    · omega
    · exact Nat.lt_succ_of_lt e.1
  fits := by
    intro j
    let B : Bits := fun k q i j => if j = x then U k q i else j < x ∧ A k q i j
    have left : ∀ ⦃k q i j⦄, j < x → (B k q i j ↔ A k q i j) := by
      intro k q i j l
      simp [B,l,Nat.ne_of_lt l]
    change Fits B j (col B j)
    by_cases ex : j = x
    · subst j
      have et : col B x = U := by funext k q i; simp [col,B]
      rw [et]
      refine ⟨h.shape,?_,?_,?_,?_,h.layer,h.finite⟩
      · exact fun e l => (left (h.shape e).2).mpr (h.source e l)
      · exact fun e b l => (left (h.shape b).2).mpr (h.prior e b l)
      · exact fun e l => (h.branch e l).trans (left (h.shape e).2).symm
      · exact fun e g => h.refine e ((left (Nat.lt_of_le_of_lt (h.shape e).1 (h.shape e).2)).mp g)
    by_cases l : j < x
    · have et : col B j = col A.bit j := by funext k q i; exact propext (left l)
      rw [et]
      have g := A.fits j
      refine ⟨g.shape,?_,?_,?_,?_,g.layer,g.finite⟩
      · exact fun e t => (left (Nat.lt_trans (lt e) l)).mpr (source e t)
      · exact fun e b t => (left (Nat.lt_trans (lt b) l)).mpr (prior e b t)
      · exact fun e t => (branch e t).trans (left (Nat.lt_trans (lt e) l)).symm
      · exact fun e t => refine e ((left (Nat.lt_of_le_of_lt (le e) (Nat.lt_trans (lt e) l))).mp t)
    · have none : ∀ {k q i}, ¬ col B j k q i := by simp [col,B,ex,l]
      exact ⟨fun e => False.elim (none e),fun e => False.elim (none e),
        fun e => False.elim (none e),fun e => False.elim (none e),
        fun e => False.elim (none e),fun e => False.elim (none e),0,fun e => False.elim (none e)⟩

variable {U : Column}

@[simp] theorem put_n (h : Fits A.bit x U) : (A.put x U h).n = x+1 := rfl

@[simp] theorem put_last (h : Fits A.bit x U) : (A.put x U h) k q i x ↔ U k q i := by
  simp [put]

theorem put_same (h : Fits A.bit x U) : Same (A.put x U h) A x := by
  intro k q i j l
  simp [put,l,Nat.ne_of_lt l]

theorem column_ext {j} (same : Same A B j) (ha : A.n = j+1) (hb : B.n = j+1)
    (colEq : ∀ {k q i}, A k q i j ↔ B k q i j) : A = B := by
  apply ext (ha.trans hb.symm)
  intro k q i t l
  rw [ha] at l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | e
  · exact colEq
  · exact same e

end Table
end OneY.Normalization
