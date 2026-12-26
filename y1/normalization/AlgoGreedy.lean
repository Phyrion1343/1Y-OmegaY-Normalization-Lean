import AlgoInterval

/-! # Greedy inversion of the cumulative masses -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

/-- Select the least row whose cumulative mass reaches the excess
over the source value. The layer bound is the excess itself. -/
def takeMass (P : Totals) (i a : Nat) : Label :=
  if a = 0 then ⊥ else
    let k := first a (fun j => a ≤ P i (key j i))
    let q := first (i+1) (fun t => a ≤ P i (key k t))
    key k q

def readColumn (M : Mat) (P : Totals) : Nat → Nat → Col
  | 0, _ => fun _ => ⊥
  | i+1, d =>
    let h := takeMass P i (d - value P i (M i))
    let C := readColumn M P i (d - P i h)
    fun j => if j = i then h else C j

theorem takeMass_eq (w : Weights M P n) (l : i < n) (u : Shows A M n)
    (v : Valid A i h) (s : a ≤ P i h) (e : ∀ j < h, P i j < a) :
    takeMass P i a = h := by
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · rw [w.bot l] at s
    rw [takeMass,if_pos (Nat.eq_zero_of_le_zero s)]
  have y := e _ (u.prev l k q).lt
  have z := Nat.lt_of_le_of_lt (w.prev_bound l k q) y
  have b := (valid_key.mp v).le
  have f := first_eq (P:=fun j => a ≤ P i (key j i)) z
    (s.trans (w.mono l (key_le.mpr (.inr ⟨rfl,b⟩))))
    (fun j t => Nat.not_le_of_lt (e _ (key_lt.mpr (.inl t))))
  have g := first_eq (P:=fun j => a ≤ P i (key k j)) (Nat.lt_succ_of_le b) s
    (fun j t => Nat.not_le_of_lt (e _ (key_lt.mpr (.inr ⟨rfl,t⟩))))
  have p : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) z)
  simp only [takeMass,if_neg p,f,g]

theorem takeMass_entry (u : Shows A M n) (w : Weights M P n) (o : Ordered A)
    (v : Column A x C) (e : i < x) (l : i < n) :
    takeMass P i (value P (i+1) C - value P i (M i)) = C i := by
  obtain ⟨z,y⟩ := value_interval u w o v e l
  apply takeMass_eq w l u (v e).valid (by omega)
  intro j t
  have := y j t
  omega

theorem read_prefix (u : Shows A M n) (w : Weights M P n) (o : Ordered A)
    (v : Column A x C) (e : i ≤ x) (l : i ≤ n) :
    ∀ j < i, readColumn M P i (value P i C) j = C j := by
  induction i with
  | zero => intro j t;omega
  | succ i ih =>
    have g : i < x := e
    have f : i < n := l
    intro j t
    rw [readColumn]
    simp only [takeMass_entry u w o v g f]
    split
    · rename_i z;rw [z]
    refine Eq.trans ?_ (ih g.le f.le j (by omega))
    rw [value_next,Nat.add_sub_cancel]

theorem read_correct (u : Shows A M x) (w : Weights M P x) (o : Ordered A)
    (v : Column A x C) : Column A x (readColumn M P x (value P x C)) := by
  intro i l
  rw [read_prefix u w o v le_rfl le_rfl _ l]
  exact v l

end OneY.Normalization.Machine
