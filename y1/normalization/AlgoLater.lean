import AlgoLocal

/-! # The optional right-to-left search returns an admissible edit -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}
variable {R U : Sheet} {protect : Bool}

/-- The only candidate for a fixed raised prefix is its first
different column. A later choice also needs the local reachability test. -/
def tryLater (M : Mat) (n m : Nat) : Option Nat :=
  let t := first n (fun i => m < i ∧ test M m i ≠ .eq)
  if 0 < m ∧ t < n ∧ test M m t = .lt ∧ relative M m (t-offset (anchor M m) m t) = true
    then some t else none

def later (M : Mat) (n m t : Nat) : Nat → Nat × Nat
  | 0 => (m,t)
  | j+1 => if j+1 ≤ m then (m,t) else
    match tryLater M n (j+1) with
    | some x => (j+1,x)
    | none => later M n m t j

def Admissible (A : Table) (z : Nat × Nat) :=
  ∃ w : Gate A, w.m = z.1 ∧ w.last = z.2

theorem tryLater_ok (u : Shows A M A.n) (o : Ordered A)
    (h : tryLater M A.n m = some t) : Admissible A (m,t) := by
  let P := fun i => m < i ∧ test M m i ≠ .eq
  let x := first A.n P
  change (if 0 < m ∧ x < A.n ∧ test M m x = .lt ∧
    relative M m (x-offset (anchor M m) m x) = true then some x else none) = some t at h
  split at h
  case isFalse => contradiction
  rename_i c
  obtain rfl := Option.some.inj h
  obtain ⟨b,l,e,g⟩ := c
  have y : P x := first_ok l
  have f : accepts M m x := by
    refine ⟨b,y.1,?_,e⟩
    intro j z w
    by_contra p
    exact Nat.not_le_of_lt z (first_le (P:=P) (Nat.lt_trans z l) ⟨w,p⟩)
  exact later_gate u o f l g

theorem later_ok (u : Shows A M A.n) (o : Ordered A)
    (h : locate M A.n = some (m,t)) (b : Nat) : Admissible A (later M A.n m t b) := by
  induction b with
  | zero => exact initial_gate u o h
  | succ j ih =>
    rw [later]
    split
    · exact initial_gate u o h
    cases f : tryLater M A.n (j+1) with
    | some x => exact tryLater_ok u o f
    | none => exact ih

def fastChange (R : Sheet) (m t : Nat) : Sheet :=
  let z := later R.cols R.n m t (R.n-2)
  changeAt R (site R.cols z.1 z.2) false

theorem fastChange_ok (u : Records A R) (o : Ordered A) (h : locate R.cols R.n = some (m,t)) :
    ∃ B, Edit A B ∧ Records B (fastChange R m t) := by
  rw [u.len] at h
  obtain ⟨w,y,z⟩ := later_ok u.shows o h (A.n-2)
  obtain ⟨B,v⟩ := Rewrite.exists_for w false
  refine ⟨B,.inl ⟨w,false,v⟩,?_⟩
  simp only [fastChange,u.len,←y,←z,site_eq u.shows w]
  exact change_ok u v

end OneY.Normalization.Machine
