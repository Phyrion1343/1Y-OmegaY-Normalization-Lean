import AlgoBelow
import AlgoTop

/-! # Reading a peak, its left triangle and its decrement -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def lower (M : Mat) (x : Nat) (C : Col) : Col :=
  let y := peak C x
  let e := prev M y (C y)
  fun i => if i < y then M y i else if i = y then e else C i

theorem Before.read (p : Peak A x K r y) (w : Before A y K r h) :
    Reads p.down y x h := by
  apply (w.valid.change p.down_same p.left).read
  intro k q
  rw [p.right_iff le_rfl]
  constructor
  · rintro ⟨b,d⟩
    have t := (reads_key.mpr p.edge).high b
    have e : key k q ≠ key K r := fun v => d ⟨rfl,key_eq.mp v⟩
    exact ⟨(at_row b).change p.down_same p.left,w.greatest (at_row b) (lt_of_le_of_ne t e)⟩
  rintro ⟨z,t⟩
  have g := lt_of_le_of_lt t w.lt
  refine ⟨(z.change p.down_same.symm p.left).down p.bit (key_le.mp g.le),?_⟩
  rintro ⟨_,rfl,rfl⟩
  exact lt_irrefl _ g

theorem lower_at (u : Shows A M x) (p : Peak A x K r y)
    (v : Column p.down x C) : C y = prev M y (key K r) :=
  (v p.left).eq ((u.prev p.left K r).read p)

theorem lower_column (u : Shows A M x) (v : Column A x C)
    (p : Peak A x K r y) : Column p.down x (lower M x C) := by
  intro i l
  unfold lower
  rw [v.peak_eq p]
  split
  · rename_i e
    exact (u p.left e).shifted (p.left_iff e).symm
  rename_i e
  split
  · rename_i t
    subst i
    rw [(v p.left).edge p.edge]
    exact (u.prev p.left _ _).read p
  rename_i t
  apply (v l).shifted
  intro k q
  rw [p.right_iff (Nat.le_of_not_lt e)]
  exact (and_iff_left (fun z => t z.1)).symm

theorem down_right (p : Peak A x K r y) (l : y < i) :
    p.down k q i x ↔ A k q i x := by
  rw [p.right_iff l.le]
  exact and_iff_left (fun z => (Nat.ne_of_gt l) z.1)

/-- To the left of a peak the column agrees with its parent up to
the height of the peak, with rounding in the source column. -/
theorem peak_left (p : Peak A x K r y) (l : i < y) :
    A k q i x ↔ A k q i y ∧ key k q ≤ key K r := by
  constructor
  · intro b
    have z := p.high b
    exact ⟨(branch (p.lower_path b ((Table.le b).trans l.le)) l).mp b,
      key_le.mpr (by omega)⟩
  rintro ⟨b,t⟩
  have f : RowAt A y k q := .inr (Table.root b)
  exact Table.trans b (f.down p.bit (key_le.mp t))

theorem cap_read (u : Shows A M n) (l : i < n) (v : Reads A i j h)
    (e : ∀ {k q}, A k q i x ↔ A k q i j ∧ key k q ≤ h') :
    Reads A i x (min h (floor M i h')) := by
  apply (v.valid.min (u.floor_valid l h')).read
  intro k q
  rw [e,v.bit,le_min_iff]
  exact ⟨fun ⟨⟨b,t⟩,s⟩ => ⟨b,t,(u.floor_iff l b).mpr s⟩,
    fun ⟨b,t,s⟩ => ⟨⟨b,t⟩,(u.floor_iff l b).mp s⟩⟩

theorem peak_lead (u : Shows A M x) (p : Peak A x K r y) (l : i < y) :
    Reads A i x (min (M y i) (floor M i (key K r))) :=
  cap_read u (Nat.lt_trans l p.left) (u p.left l) (peak_left p l)

end OneY.Normalization.Machine
