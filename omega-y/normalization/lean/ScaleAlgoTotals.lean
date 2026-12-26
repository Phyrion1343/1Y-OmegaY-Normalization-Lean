import ScaleAlgoFeed

/-!
Force each profile before constructing the next one. The resulting lookup functions agree extensionally with the weight recursion.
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
variable {P' V' : Weights}
open Finset
structure Cached where
  get : Weights

@[noinline] def Cached.next (W : Cached) (i : ℕ) (C : Col) : Cached :=
  let a := (distinct C).map fun p => (p.1,W.get p)
  let f := fun K : Addr => 1 + (a.map fun p => if K < p.1 then p.2 else 0).sum
  ⟨storeCost f i W.get⟩

def totals (M : Mat) : ℕ → Cached
  | 0 => ⟨fun _ => 0⟩
  | n+1 => (totals M n).next n (M n)

theorem totals_eq (M : Mat) (n : ℕ) : (totals M n).get = weights M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [totals,Cached.next,ih,weights]
    rfl

def readQuick (R : Sheet) : List Nat :=
  readAll R.cols (totals R.cols R.n).get R.n

theorem readQuick_eq (R : Sheet) : readQuick R = R.read := by
  rw [readQuick,totals_eq];rfl

def quickStart (e : Expr) : State :=
  ⟨quickInput e,_,quickInput_ok e,code_order e⟩

theorem quickRound (e : Expr) : readQuick (quickInput e) = e.val := by
  rw [readQuick_eq];exact (quickInput_ok e).read

def greedyDigits (e : Expr) : List Nat := readQuick (run (quickStart e))

theorem greedyDigits_eq (e : Expr) : greedyDigits e = (normal e).val := by
  rw [greedyDigits,readQuick_eq]
  exact (run_ok (quickStart e) e (quickInput_ok e) .refl).read

def greedyResult (e : Expr) : Expr :=
  ⟨greedyDigits e,by rw [greedyDigits_eq];exact (normal e).property⟩

theorem greedyResult_eq (e : Expr) : greedyResult e = normalize e := by
  rw [normalize_eq];exact Subtype.ext (greedyDigits_eq e)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.totals_eq
#print axioms OmegaY.Normalization.Scale.Machine.quickRound
#print axioms OmegaY.Normalization.Scale.Machine.greedyResult_eq
