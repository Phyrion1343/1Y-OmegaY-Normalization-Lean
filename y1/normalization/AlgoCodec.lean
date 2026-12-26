import AlgoProfiles
import AlgoGreedy
import AlgoReadValue

/-! # Computable two-way conversion between digits and tables -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

open ZeroY (Expr)
variable {e : Expr}

/-- Read digits from left to right. Each column is reconstructed
from right to left by the interval test. -/
def build (e : Expr) : Nat → Mat × Totals
  | 0 => (fun _ _ => ⊥,fun _ _ => 0)
  | n+1 =>
    let (M,P) := build e n
    let C := (memo n (readColumn M P n (digit e n))).get
    let N := setAt M n C
    (N,(addProfile N P n).get)

def encode (e : Expr) : Mat := (freeze (build e (length e)).1 (length e)).get

def decode (M : Mat) (n : Nat) : List Nat :=
  let P := (profiles M n).get
  List.ofFn (n:=n) fun i => value P i.val (M i.val)

theorem read_digit (l : x < length e) (u : Shows (code e) M x) (w : Weights M P x) :
    Column (code e) x (readColumn M P x (digit e x)) := by
  obtain ⟨C,c⟩ := exists_column (code e) x
  rw [←value_digit l u w c]
  exact read_correct u w (code_ordered _) c

theorem build_ok (e : Expr) (l : n ≤ length e) :
    Shows (code e) (build e n).1 n ∧ Weights (build e n).1 (build e n).2 n := by
  induction n with
  | zero =>
    constructor
    · intro j h;omega
    · intro j h;omega
  | succ n ih =>
    obtain ⟨u,w⟩ := ih (Nat.le_of_succ_le l)
    have g : n < length e := l
    have z := read_digit g u w
    simp only [build,memo_eq]
    exact ⟨u.set z,w.add fun _ t => (set_other _ _ t).symm⟩

theorem encode_ok (e : Expr) : Shows (code e) (encode e) (length e) := by
  rw [encode,freeze_eq]
  exact (build_ok e le_rfl).1

theorem decode_ok (u : Shows (code e) M (length e)) :
    decode M (length e) = e.values := by
  unfold decode
  apply List.ext_getElem
  · simp [length]
  intro i b a
  rw [List.getElem_ofFn]
  change value (profiles M (length e)).get i (M i) = _
  have l : i < length e := a
  rw [value_digit l (u.trim l.le) ((profiles_ok M (length e)).trim l.le) (u l)]
  simp [digit,List.getElem?_eq_getElem a]

theorem round_trip (e : Expr) : decode (encode e) (length e) = e.values :=
  decode_ok (encode_ok e)

#print axioms round_trip

end OneY.Normalization.Machine
