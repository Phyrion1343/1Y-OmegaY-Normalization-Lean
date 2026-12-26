import AlgoLocal

/-! # Certification of the optional full-copy contraction -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}
variable {R U : Sheet} {protect : Bool}

/-- Test one whole virtual copy, retaining the final rather than the
decremented last column. -/
def virtualColumn (M : Mat) (a m j : Nat) : Col :=
  copy M a (m-a) ((headUp M m).cols (j-(m-a)))

def virtualTest (M : Mat) (a m j : Nat) : Prop :=
  cmp (virtualColumn M a m j) (M j) j = .eq

instance (M : Mat) (a m j : Nat) : Decidable (virtualTest M a m j) := by
  unfold virtualTest;infer_instance

theorem virtual_col (u : Shows A M A.n) (p : Rise A G m K r a)
    (v : Virtual p.peak T) (l : m < j) (e : j < T.n) :
    Column T j (virtualColumn M a m j) := by
  have w := v.width
  have t := p.peak.left
  have b : a < j-(m-a) := by omega
  have f : j-(m-a) < m+1 := by omega
  have y : j-(m-a) < G.n := by rw [p.width];exact f
  have s := u.change (v.start.trans p.same) p.bound_col
  have z := copy_column ((raised_ok u p).shows y) v.packed f b
    (show Shows T M (a+(m-a)+1) by rw [Nat.add_sub_of_le t.le];exact s)
  rw [push_right _ b.le,Nat.sub_add_cancel (by omega : m-a ≤ j)] at z
  exact z

theorem virtual_match (u : Shows A M A.n) (p : Rise A G m K r a)
    (v : Virtual p.peak T) (e : A.n = m+(m-a)+1)
    (f : ∀ j < A.n, m < j → virtualTest M a m j) : T = A := by
  have w := v.width.trans e.symm
  suffices h : ∀ n ≤ A.n, Same T A n from (h _ le_rfl).eq w rfl
  intro n l
  induction n with
  | zero => intro k q i j t;omega
  | succ n ih =>
    rcases Nat.lt_or_ge m n with g|g
    · have s := ih (Nat.le_of_succ_le l)
      have y := virtual_col u p v g (l.trans_eq w.symm)
      exact s.extend ((cmp_iff y (u l) s le_rfl le_rfl).1.mp (f _ l g))
    exact (v.start.trans p.same).restrict (Nat.succ_le_succ g)

def foldable (M : Mat) (n m : Nat) :=
  let a := anchor M m
  let x := n-1
  0 < m ∧ m < n ∧ n = m+(m-a)+1 ∧
    move a (m-a) (raisedCol M m a) = top (M x) x ∧
    ∀ j < n, m < j → virtualTest M a m j

instance (M : Mat) (n m : Nat) : Decidable (foldable M n m) := by
  unfold foldable;dsimp only;infer_instance

def contract (R : Sheet) : Option Sheet :=
  let x := R.n-1
  let m := peak (R.cols x) x
  if foldable R.cols R.n m then some (headUp R.cols m) else none

theorem foldable_ok (u : Shows A M A.n) (o : Ordered A) (h : foldable M A.n m) :
    ∃ B, Edit A B ∧ Records B (headUp M m) := by
  obtain ⟨p,l,w,_,f⟩ := h
  obtain ⟨G,K,r,a,v⟩ := o.rise p l
  have s := (controller u l v).2
  rw [s] at w f
  obtain ⟨T,g⟩ := v.peak.virtual_exists
  have y := virtual_match u v g w f
  subst T
  exact ⟨G,.inr ⟨m,K,r,a,v.peak,v.width,v.ordered,g⟩,raised_ok u v⟩

theorem contract_ok (u : Records A R) (o : Ordered A) (h : contract R = some U) :
    ∃ B, Edit A B ∧ Records B U := by
  simp only [contract,u.len] at h
  split at h
  · rename_i z
    obtain rfl := Option.some.inj h
    exact foldable_ok u.shows o z
  contradiction

end OneY.Normalization.Machine
