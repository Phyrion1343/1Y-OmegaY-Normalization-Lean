import ScaleAlgoLater

/-!
Checking a complete virtual copy before contraction. The last column uses the raised source. Equality of the entire copy is established before invoking the cofinality result.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
variable {U' R' R₀ R₁ : Sheet}
def virtualColumn (M : Mat) (a m j : Nat) : Col :=
  let i := j-(m-a)
  copy M a (m-a) i ((headUp M m).cols i)

def virtualTest (M : Mat) (a m j : Nat) : Prop :=
  agree (virtualColumn M a m j) (M j) j

instance (M : Mat) (a m j : Nat) : Decidable (virtualTest M a m j) := by
  unfold virtualTest;infer_instance

theorem virtual_col (u : Shows A M A.n) (p : Rise A G m K a)
    (v : Virtual p.peak T) (l : m < j) (e : j < T.n) (s : Same T A j) (q : j < A.n) :
    Reads T j (virtualColumn M a m j) := by
  have w := v.width
  have t := p.peak.left
  have b : a < j-(m-a) := by omega
  have f : j-(m-a) < m+1 := by omega
  have y : j-(m-a) < G.n := by rw [p.width];exact f
  have z := copy_eq (v.packed.restrict f)
    (u.change s (by omega : j-(m-a)+(m-a) ≤ A.n) (by omega)) b ((raised_ok u p).shows y)
  rw [Nat.sub_add_cancel (by omega : m-a ≤ j)] at z
  exact z

theorem virtual_match (u : Shows A M A.n) (p : Rise A G m K a)
    (v : Virtual p.peak T) (e : A.n = m+(m-a)+1)
    (f : ∀ j < A.n, m < j → virtualTest M a m j) : T = A := by
  have w := v.width.trans e.symm
  suffices h : ∀ n ≤ A.n, Same T A n from (h _ le_rfl).eq w rfl
  intro n l
  induction n with
  | zero => intro k i j t;omega
  | succ n ih =>
    rcases Nat.lt_or_ge m n with g|g
    · have s := ih (Nat.le_of_succ_le l)
      have y := virtual_col u p v g (l.trans_eq w.symm) s l
      exact s.column ((agree_iff y (u l)).mp (f _ l g))
    exact (v.start.trans p.same).restrict (Nat.succ_le_succ g)

def foldable (M : Mat) (n m : Nat) :=
  let a := anchor M m
  let x := n-1
  0 < m ∧ m < n ∧ n = m+(m-a)+1 ∧
    (nextKey M a (M m)).map (push a (m-a)) = top (M x) ∧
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
  obtain ⟨G,K,a,v⟩ := o.rise p l
  have s : anchor M m = a := rise_index v (u.restrict l.le) (u l)
  rw [s] at w f
  obtain ⟨T,g,_⟩ := v.peak.virtual_exists
  have y := virtual_match u v g w f
  subst T
  exact ⟨G,.inr ⟨m,K,a,v.peak,v.width,v.ordered,g⟩,raised_ok u v⟩

theorem contract_ok (u : Records A R') (o : Ordered A) (h : contract R' = some U') :
    ∃ B, Edit A B ∧ Records B U' := by
  simp only [contract,u.len] at h
  split at h
  · next z =>
    obtain rfl := Option.some.inj h
    exact foldable_ok u.shows o z
  contradiction

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.virtual_match
#print axioms OmegaY.Normalization.Scale.Machine.contract_ok
