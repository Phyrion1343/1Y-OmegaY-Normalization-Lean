import ScaleAlgoBalance

/-!
Numerical decoding by finite sums, proved inverse to the code on all legal expressions.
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
variable {e : Expr}

theorem satisfies.restrict (z : satisfies M n P') (l : m ≤ n) : satisfies M m P' :=
  fun {_} b => z (b.trans_le l)

theorem last_mass (r : 0 < len e) (u : Shows (code e) M (len e))
    (z : satisfies M (len e) P') (m : ℕ)
    (v : Reads (code (snoc e r m)) (len e) C) :
    mass P' C = m+1 := by
  induction m generalizing C with
  | zero => exact mass_blank v (snoc_blank r) P'
  | succ m ih =>
    obtain ⟨K,a,p,g⟩ := snoc_down r m
    have t := u.change (snoc_pre r (m+1)) le_rfl le_rfl
    have l := down_column p t v
    rw [mass_step p t v l z]
    rw [g] at l
    exact congrArg Nat.succ (ih l)

def readAll (M : Mat) (P : Weights) (n : ℕ) :=
  (List.range n).map fun j => mass P (M j)

theorem readAll_ok (u : Shows (code e) M (len e)) (z : satisfies M (len e) P') :
    readAll M P' (len e) = e.val := by
  induction e using word_induction with
  | nil e h =>
    rw [h,List.length_eq_zero_iff.mp h];rfl
  | one e h =>
    rw [h] at u ⊢
    have v := mass_blank (u (Nat.zero_lt_one)) (at_one (front:=[]) (single_word h)) P'
    rw [single_word h]
    exact congrArg (fun n => [n]) v
  | more e r m ih =>
    rw [snoc_len] at u z ⊢
    have t := u.change (snoc_pre r m).symm (Nat.le_succ _) le_rfl
    have b := z.restrict (Nat.le_succ _)
    rw [readAll,List.range_succ,List.map_append,List.map_singleton]
    rw [last_mass r t b m (u (Nat.lt_succ_self _)),← show readAll M P' (len e) =
        (List.range (len e)).map (fun j => mass P' (M j)) from rfl,ih t b]
    rfl

def decode (M : Mat) (n : Nat) : List Nat := readAll M (weights M n) n

theorem decode_ok (u : Shows (code e) M (len e)) : decode M (len e) = e.val :=
  readAll_ok u (weights_ok u)

def Sheet.read (T : Sheet) : List Nat := decode T.cols T.n

theorem Records.read {T : Sheet} (u : Records (code e) T) : T.read = e.val := by
  have v := u.shows
  rw [code_n] at v
  rw [Sheet.read,u.len,code_n]
  exact decode_ok v

theorem round_trip (e : Expr) : (input e).read = e.val := (input_ok e).read

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.decode_ok
#print axioms OmegaY.Normalization.Scale.Machine.round_trip
