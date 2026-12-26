import AlgoLower
import AlgoNext
import AlgoCompare

/-! # Inverting a decrement by the last matching prefix -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def upIndex (M : Mat) (x : Nat) (C : Col) : Nat :=
  last x (fun j => cmp (M j) C j = .eq)

def lead (M : Mat) (y : Nat) (h : Label) (C : Col) : Col :=
  fun i => if i < y then min (M y i) (floor M i h) else if i = y then h else C i

def up (M : Mat) (x : Nat) (C : Col) : Col :=
  let y := upIndex M x C
  lead M y (nextKey M y (C y)) C

theorem up_index (p : Peak A x K r y) (o : Ordered A)
    (u : Shows A M x) (v : Column p.down x C) : upIndex M x C = y := by
  have t := u.change p.down_same (Nat.le_refl _)
  apply last_eq p.left
  · apply cmp_match (t p.left) v le_rfl p.left.le
    intro k q i z
    rw [p.down_same p.left,p.left_iff z]
  intro j w e z
  have g := (cmp_iff (t e) v (Same.refl _ j) le_rfl e.le).1.mp z
  exact Nat.not_le_of_lt w (p.max_return o e g)

theorem lead_column (p : Peak A x K r y) (u : Shows A M x)
    (v : ∀ i, y < i → i < x → Reads A i x (C i)) :
    Column A x (lead M y (key K r) C) := by
  intro i l
  rcases Nat.lt_trichotomy i y with a|rfl|a
  · rw [lead,if_pos a]
    exact peak_lead u p a
  · rw [lead,if_neg (Nat.lt_irrefl _),if_pos rfl]
    exact reads_key.mpr p.edge
  rw [lead,if_neg (Nat.not_lt.mpr a.le),if_neg (Nat.ne_of_gt a)]
  exact v _ a l

theorem raised_label (p : Peak A x K r y) (u : Shows A M x)
    (v : Column p.down x C) : nextKey M y (C y) = key K r := by
  rw [lower_at u p v,u.next_prev p.left (at_row p.bit)]

theorem right_guard (p : Peak A x K r y) (u : Shows A M x)
    (v : Column p.down x C) (a : y < i) (l : i < x) :
    C i < nextKey M y (C y) := by
  rw [raised_label p u v]
  rcases label_cases (C i) with e|⟨k,q,e⟩
  · rw [e];exact bot_key
  have h := p.high ((down_right p a).mp ((v l).get e))
  rw [e,key_lt];omega

theorem up_column (p : Peak A x K r y) (o : Ordered A)
    (u : Shows A M x) (v : Column p.down x C) : Column A x (up M x C) := by
  unfold up
  simp only [up_index p o u v,raised_label p u v]
  exact lead_column p u fun _ a l => (v l).shifted (down_right p a)

end OneY.Normalization.Machine
