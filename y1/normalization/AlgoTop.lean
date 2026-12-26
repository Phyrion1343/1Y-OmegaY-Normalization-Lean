import AlgoSearch

/-! # Peak and bottom ancestor searches -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def top (C : Col) : Nat → Label
  | 0 => ⊥
  | n+1 => max (top C n) (C n)

def peak (C : Col) (n : Nat) : Nat :=
  let h := top C n
  last n (fun i => C i = h)

def parent (C : Col) (n : Nat) := last n (fun i => C i ≠ ⊥)

/-- Follow the bottom ancestor chain to the first vertex above a.
The chain is already stored in the column, in increasing order. -/
def child (M : Mat) (x a : Nat) :=
  first (x+1) (fun i => a < i ∧ (i = x ∨ M x i ≠ ⊥))

theorem top_le : top C n ≤ h ↔ ∀ i < n, C i ≤ h := by
  induction n with
  | zero => simp [top]
  | succ n ih =>
    rw [top,max_le_iff,ih]
    constructor
    · rintro ⟨f,g⟩ i j
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j) with rfl|b
      · exact g
      exact f _ b
    intro f
    exact ⟨fun _ b => f _ (Nat.lt_succ_of_lt b),f _ (Nat.lt_succ_self n)⟩

theorem le_top (C : Col) (l : i < n) : C i ≤ top C n :=
  (top_le.mp le_rfl) i l

theorem Column.top_eq (u : Column A j C) (p : Peak A j K r y) : top C j = key K r := by
  apply le_antisymm
  · refine top_le.mpr fun i l => (u l).le.mpr ?_
    intro k q b
    have := p.high b
    rw [key_le];omega
  exact le_trans ((u p.left).high p.bit) (le_top _ p.left)

theorem Column.peak_eq (u : Column A j C) (p : Peak A j K r y) : peak C j = y := by
  unfold peak
  dsimp only
  rw [u.top_eq p]
  apply last_eq p.left ((u p.left).edge p.edge)
  intro i l v e
  exact Nat.not_le_of_lt l ((p.high ((u v).get e)).2.2 rfl rfl)

theorem Column.blank (u : Column A j C) : top C j = ⊥ ↔ Blank A j := by
  constructor
  · intro g k q i b
    exact key_not_le (((u (Table.lt b)).high b).trans ((le_top C (Table.lt b)).trans_eq g))
  intro h
  apply le_antisymm _ bot_le
  exact top_le.mpr fun _ l => (u l).le.mpr fun ⦃_ _⦄ b => False.elim (h b)

theorem Column.parent_eq (u : Column A j C) (p : Child A a j) : parent C j = a := by
  exact last_eq (P:=fun i => C i ≠ ⊥) p.path.lt ((u p.path.lt).yes.mpr p.path)
    fun _ l v e => p.last l ((u v).yes.mp e)

theorem Shows.child_eq (u : Shows A M n) (l : x < n)
    (p : Child A a b) (e : Contains A b x) : child M x a = b := by
  have f := e.le
  apply first_eq (by omega : b < x+1)
  · refine ⟨p.path.lt,?_⟩
    rcases e with rfl|w
    · exact .inl rfl
    exact .inr ((u l w.lt).yes.mpr w)
  rintro j v ⟨l',e'|g⟩
  · omega
  have h := (u l (by omega : j < x)).yes.mp g
  exact p.last l' (((show Contains A j x from .inr h).earlier e v.le).resolve_left (Nat.ne_of_lt v))

end OneY.Normalization.Machine
