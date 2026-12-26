import AlgoJoin
import AlgoBisection
import AlgoCodec

/-! # Large-digit encoding and decoding agree with the simple implementation -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

open ZeroY (Expr)

def addFast (M : Mat) (P : Totals) (i : Nat) : Stored Totals :=
  ⟨setAt P i (compressed M P i).get⟩

theorem addFast_eq (w : Weights M P i) (s : ∀ j < i, M j = N j) :
    addFast N P i = addProfile N P i := by
  have v : Weights N P i := by
    intro j l h
    rw [w l]
    exact mass_congr (s j l) (fun _ _ => rfl) h
  simp only [addFast,addProfile,compressed_eq v,profile_eq]

def profilesFast (M : Mat) : Nat → Stored Totals
  | 0 => ⟨fun _ _ => 0⟩
  | n+1 => addFast M (profilesFast M n).get n

theorem profilesFast_eq (M : Mat) (n : Nat) : profilesFast M n = profiles M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [profilesFast,profiles,ih,addFast_eq (N:=M) (profiles_ok M n) (fun _ _ => rfl)]

def decodeFast (M : Mat) (n : Nat) : List Nat :=
  let P := (profilesFast M n).get
  List.ofFn (n:=n) fun i => value P i.val (M i.val)

theorem decodeFast_eq (M : Mat) (n : Nat) : decodeFast M n = decode M n := by
  rw [decodeFast,profilesFast_eq];rfl

def buildFast (e : Expr) : Nat → Mat × Totals
  | 0 => (fun _ _ => ⊥,fun _ _ => 0)
  | n+1 =>
    let (M,P) := buildFast e n
    let C := (memo n (readFast M P n (digit e n))).get
    let N := setAt M n C
    (N,(addFast N P n).get)

theorem buildFast_eq (e : Expr) (l : n ≤ length e) : buildFast e n = build e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u := Nat.le_of_succ_le l
    have w := (build_ok e u).2
    rw [buildFast,build,ih u]
    simp only [memo_eq,readFast_eq w]
    rw [addFast_eq w (N:=setAt (build e n).1 n
      (readColumn (build e n).1 (build e n).2 n (digit e n))) (fun _ h => (set_other _ _ h).symm)]

#print axioms buildFast_eq
#print axioms decodeFast_eq

end OneY.Normalization.Machine
