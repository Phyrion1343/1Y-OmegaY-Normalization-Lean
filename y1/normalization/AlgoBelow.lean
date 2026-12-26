import AlgoSearch

/-! # Predecessor and floor at a specified column -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

/-- The row test only consults the column of its prospective source. -/
def hasRow (M : Mat) (i K q : Nat) := q = i ∨ q < i ∧ key K q ≤ M i q
instance (M : Mat) (i K q : Nat) : Decidable (hasRow M i K q) := by
  unfold hasRow;infer_instance

def Valid (A : Table) (i : Nat) (h : Label) :=
  ∀ ⦃k q⦄, h = key k q → RowAt A i k q

theorem valid_bot : Valid A i ⊥ := fun ⦃_ _⦄ h => False.elim (key_bot h.symm)
theorem valid_key : Valid A i (key k q) ↔ RowAt A i k q := by
  refine ⟨fun u => u rfl,fun v K r e => ?_⟩
  obtain ⟨rfl,rfl⟩ := key_eq.mp e
  exact v

theorem Valid.min (u : Valid A i h) (v : Valid A i h') : Valid A i (min h h') := by
  rcases le_total h h' with e|e
  · rwa [min_eq_left e]
  rwa [min_eq_right e]

theorem Valid.change (v : Valid A i h) (s : Same B A n) (l : i < n) : Valid B i h :=
  fun ⦃_ _⦄ e => (v e).change s l

theorem Reads.valid (u : Reads A i j h) : Valid A i h := fun ⦃_ _⦄ e => at_row (u.get e)

theorem Valid.read (v : Valid A i h)
    (e : ∀ k q, A k q i j ↔ RowAt A i k q ∧ key k q ≤ h) : Reads A i j h :=
  ⟨fun ⦃k q⦄ b => ((e k q).mp b).2,fun ⦃k q⦄ y => (e k q).mpr ⟨v y,le_of_eq y.symm⟩⟩

def priorLayer (i k : Nat) : Label := if k = 0 then ⊥ else key (k-1) i

def under (M : Mat) (i k b : Nat) : Label :=
  let j := last (i+1) (fun q => q < b ∧ hasRow M i k q)
  if j < i+1 then key k j else priorLayer i k

def prev (M : Mat) (i : Nat) (h : Label) : Label :=
  under M i (tier h) (rootOf h)

def floor (M : Mat) (i : Nat) (h : Label) : Label :=
  if h = ⊥ then ⊥ else under M i (tier h) (rootOf h+1)

structure Before (A : Table) (i k q : Nat) (h : Label) : Prop where
  valid : Valid A i h
  lt : h < key k q
  greatest : ∀ ⦃J r⦄, RowAt A i J r → key J r < key k q → key J r ≤ h

theorem Shows.under (u : Shows A M n) (l : i < n) (k q : Nat) :
    Before A i k q (under M i k q) := by
  let P := fun t => t < q ∧ hasRow M i k t
  let j := last (i+1) P
  change Before A i k q (if j < i+1 then key k j else priorLayer i k)
  by_cases b : j < i+1
  · rw [if_pos b]
    have e : P j := last_ok (P:=P) b
    refine ⟨valid_key.mpr ((u.row l).mpr e.2),key_lt.mpr (.inr ⟨rfl,e.1⟩),?_⟩
    intro J r z h
    rcases key_lt.mp h with a|⟨rfl,a⟩
    · exact key_le.mpr (.inl a)
    exact key_le.mpr (.inr ⟨rfl,(last_found (P:=P) (Nat.lt_succ_of_le z.le)
      ⟨a,(u.row l).mp z⟩).2⟩)
  rw [if_neg b,priorLayer]
  have a : ∀ ⦃J r⦄, RowAt A i J r → key J r < key k q → J < k := by
    intro J r z h
    rcases key_lt.mp h with g|⟨rfl,g⟩
    · exact g
    exact False.elim (b (last_found (P:=P) (Nat.lt_succ_of_le z.le)
      ⟨g,(u.row l).mp z⟩).1)
  split
  · rename_i e
    exact ⟨valid_bot,bot_key,fun ⦃_ _⦄ z h => False.elim (by have := a z h;omega)⟩
  rename_i e
  refine ⟨valid_key.mpr (.inl rfl),key_lt.mpr (.inl (by omega)),?_⟩
  intro J r z h
  have := a z h
  have := z.le
  rw [key_le];omega

theorem Shows.prev (u : Shows A M n) (l : i < n) (k q : Nat) :
    Before A i k q (prev M i (key k q)) := u.under l k q

theorem Shows.floor_valid (u : Shows A M n) (l : i < n) (h : Label) :
    Valid A i (floor M i h) := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · rw [floor,if_pos rfl];exact valid_bot
  rw [floor,if_neg key_bot,tier_key,root_key]
  exact (u.under l k (q+1)).valid

theorem Shows.floor_le (u : Shows A M n) (l : i < n) (h : Label) :
    floor M i h ≤ h := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · rw [floor,if_pos rfl]
  rw [floor,if_neg key_bot,tier_key,root_key]
  have e := (u.under l k (q+1)).lt
  rcases label_cases (Machine.under M i k (q+1)) with t|⟨J,r,t⟩
  · rw [t];exact bot_le
  rw [t,key_lt] at e
  rw [t,key_le];omega

theorem Shows.floor_iff (u : Shows A M n) (l : i < n) (b : RowAt A i k q) :
    key k q ≤ floor M i h ↔ key k q ≤ h := by
  refine ⟨fun e => e.trans (u.floor_le l h),?_⟩
  intro e
  rcases label_cases h with rfl|⟨J,r,rfl⟩
  · exact False.elim (key_not_le e)
  rw [floor,if_neg key_bot,tier_key,root_key]
  apply (u.under l J (r+1)).greatest b
  rw [key_le] at e
  rw [key_lt];omega

end OneY.Normalization.Machine
