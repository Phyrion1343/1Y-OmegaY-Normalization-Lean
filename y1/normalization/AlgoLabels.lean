import Strength

/-! # Executable edge labels and their interpretation -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}

/-- A zero entry means no link. A nonzero entry consists of the
extraction layer and the index of the root of the row in that layer. -/
abbrev Label := WithBot (ℕ ×ₗ ℕ)
def key (k q : Nat) : Label := ↑(toLex (k,q))

@[simp] theorem key_le : key k q ≤ key K r ↔ k < K ∨ k = K ∧ q ≤ r :=
  WithBot.coe_le_coe.trans Prod.Lex.le_iff

@[simp] theorem key_lt : key k q < key K r ↔ k < K ∨ k = K ∧ q < r :=
  WithBot.coe_lt_coe.trans Prod.Lex.lt_iff

@[simp] theorem key_eq : key k q = key K r ↔ k = K ∧ q = r := by
  rw [le_antisymm_iff,key_le,key_le]
  omega

@[simp] theorem bot_key : (⊥ : Label) < key k q := WithBot.bot_lt_coe _
@[simp] theorem key_bot : key k q ≠ ⊥ := ne_of_gt bot_key
@[simp] theorem key_not_le : ¬key k q ≤ ⊥ := not_le_of_gt bot_key

theorem label_cases (h : Label) : h = ⊥ ∨ ∃ k q, h = key k q := by
  cases h using WithBot.recBotCoe with
  | bot => exact .inl rfl
  | coe x => exact .inr ⟨(ofLex x).1,(ofLex x).2,rfl⟩

def tier (h : Label) : Nat := ((h.unbotD (toLex (0,0))) |> ofLex).1
def rootOf (h : Label) : Nat := ((h.unbotD (toLex (0,0))) |> ofLex).2

@[simp] theorem tier_key : tier (key k q) = k := rfl
@[simp] theorem root_key : rootOf (key k q) = q := rfl

abbrev Col := Nat → Label
abbrev Mat := Nat → Col

/-- The stored entry is the largest set bit, or zero if all bits are unset. -/
structure Reads (A : Table) (i j : Nat) (h : Label) : Prop where
  high : ∀ ⦃k q⦄, A k q i j → key k q ≤ h
  get : ∀ ⦃k q⦄, h = key k q → A k q i j

def Column (A : Table) (j : Nat) (c : Col) : Prop := ∀ ⦃i⦄, i < j → Reads A i j (c i)
def Shows (A : Table) (M : Mat) (n : Nat) : Prop := ∀ ⦃j⦄, j < n → Column A j (M j)

variable {h h' : Label} {C D : Col} {M N : Mat}

theorem reads_key : Reads A i j (key k q) ↔ Edge A i j k q := by
  constructor
  · exact fun a => ⟨a.get rfl,fun ⦃_ _⦄ b => key_le.mp (a.high b)⟩
  intro e
  refine ⟨fun ⦃_ _⦄ b => key_le.mpr (e.high b),?_⟩
  intro K r v
  obtain ⟨rfl,rfl⟩ := key_eq.mp v
  exact e.bit

theorem reads_bot : Reads A i j ⊥ ↔ ¬Touch A i j := by
  constructor
  · rintro h ⟨_,_,b⟩
    exact key_not_le (h.high b)
  intro a
  exact ⟨fun ⦃_ _⦄ b => False.elim (a (touch b)),
    fun ⦃_ _⦄ e => False.elim (key_bot e.symm)⟩

theorem Reads.le (u : Reads A i j h) : h ≤ h' ↔ ∀ ⦃k q⦄, A k q i j → key k q ≤ h' := by
  refine ⟨fun v _ _ b => le_trans (u.high b) v,fun v => ?_⟩
  rcases label_cases h with e|⟨k,q,e⟩
  · rw [e];exact bot_le
  rw [e];exact v (u.get e)

theorem Reads.eq (u : Reads A i j h) (v : Reads A i j h') : h = h' :=
  le_antisymm (u.le.mpr v.high) (v.le.mpr u.high)

theorem Reads.bit (u : Reads A i j h) : A k q i j ↔ RowAt A i k q ∧ key k q ≤ h := by
  refine ⟨fun b => ⟨at_row b,u.high b⟩,?_⟩
  rintro ⟨a,e⟩
  rcases label_cases h with t|⟨K,r,t⟩
  · rw [t] at e;exact False.elim (key_not_le e)
  exact a.down (u.get t) (key_le.mp (e.trans_eq t))

theorem Reads.none (u : Reads A i j h) : h = ⊥ ↔ ¬Touch A i j :=
  ⟨fun e => reads_bot.mp (e ▸ u),fun z => u.eq (reads_bot.mpr z)⟩

theorem Reads.yes (u : Reads A i j h) : h ≠ ⊥ ↔ Touch A i j := by
  rw [Ne,u.none,not_not]

theorem Reads.shifted (u : Reads A i j h)
    (e : ∀ {k q}, A k q i j ↔ B k q a b) : Reads B a b h :=
  ⟨fun ⦃_ _⦄ w => u.high (e.mpr w),fun ⦃_ _⦄ t => e.mp (u.get t)⟩

theorem Reads.change (u : Reads A i j h) (s : Same B A n) (l : j < n) : Reads B i j h :=
  u.shifted (s.symm l)

theorem Reads.edge (u : Reads A i j h) (e : Edge A i j K r) : h = key K r :=
  u.eq (reads_key.mpr e)

theorem Reads.root (u : Reads A i j h) : rootOf h ≤ i := by
  rcases label_cases h with e|⟨_,_,e⟩
  · rw [e];exact Nat.zero_le _
  rw [e,root_key];exact Table.le (u.get e)

theorem Column.change (u : Column A j C) (s : Same B A n) (l : j < n) : Column B j C :=
  fun ⦃_⦄ i => (u i).change s l

theorem Shows.change (u : Shows A M n) (s : Same B A m) (l : m ≤ n) : Shows B M m :=
  fun ⦃_⦄ i => (u (Nat.lt_of_lt_of_le i l)).change s i

theorem Shows.trim (u : Shows A M n) (l : m ≤ n) : Shows A M m :=
  fun ⦃_⦄ i => u (Nat.lt_of_lt_of_le i l)

theorem Shows.row (u : Shows A M n) (l : i < n) :
    RowAt A i k q ↔ q = i ∨ (q < i ∧ key k q ≤ M i q) := by
  change q = i ∨ A k q q i ↔ _
  constructor
  · exact fun v => v.imp_right (fun a => ⟨Table.lt a,(u l (Table.lt a)).high a⟩)
  exact fun v => v.imp_right (fun a => (u l a.1).bit.mpr ⟨.inl rfl,a.2⟩)

end OneY.Normalization.Machine
