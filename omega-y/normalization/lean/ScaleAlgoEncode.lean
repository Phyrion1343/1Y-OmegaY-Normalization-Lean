import ScaleAlgoState

/-!
Encoding a legal word by adjoining complete columns. Iterating a certified unit increase builds the exact native diagram, including all extraction levels.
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
variable {e : Expr}

theorem word_induction {P : Expr → Prop}
    (nil : ∀ e, len e = 0 → P e)
    (one : ∀ e, len e = 1 → P e)
    (more : ∀ e (r : 0 < len e) (m : Nat), P e → P (snoc e r m)) (e : Expr) : P e := by
  generalize h : len e = n
  induction n generalizing e with
  | zero => exact nil e h
  | succ n ih =>
    by_cases l : 0 < n
    · obtain ⟨m,r,b⟩ := snoc_split h l
      rw [b] at h ⊢
      exact more _ r m (ih _ (Nat.succ.inj ((snoc_len _ r _).symm.trans h)))
    · exact one _ (h.trans (by omega))

def digit (M : Mat) (x : Nat) : Nat → Col
  | 0 => []
  | m+1 => up M x (digit M x m)

theorem digit_ok (r : 0 < len e) (u : Shows (code e) M (len e)) (m : ℕ) :
    Reads (code (snoc e r m)) (len e) (digit M (len e) m) := by
  induction m with
  | zero => exact Reads.none (snoc_blank r)
  | succ m ih =>
    obtain ⟨K,a,p,z⟩ := snoc_down r m
    rw [digit]
    exact up_column p (code_order _) (u.change (snoc_pre r _) le_rfl le_rfl) (z.symm ▸ ih)

def extend (T : Sheet) (v : Nat) : Sheet :=
  ⟨T.n+1,setAt T.cols T.n (digit T.cols T.n (v-1))⟩

def build (w : List Nat) : Sheet := w.foldl extend ⟨0,fun _ => []⟩

theorem extend_ok (r : 0 < len e) (u : Records (code e) R') (m : ℕ) :
    Records (code (snoc e r m)) (extend R' (m+1)) := by
  have h := u.len.trans (code_n _)
  have v := u.shows
  rw [code_n] at v
  refine ⟨by simp only [extend,h,code_n,snoc_len],?_⟩
  simp only [extend,h,code_n,snoc_len,Nat.add_sub_cancel]
  exact (v.change (snoc_pre r m) le_rfl le_rfl).add (digit_ok r v m)

theorem build_ok (e : Expr) : Records (code e) (build e.val) := by
  induction e using word_induction with
  | nil e h =>
    have l := List.length_eq_zero_iff.mp h
    refine ⟨by rw [code_n,h,l];rfl,?_⟩
    rw [code_n,h];exact fun {_} t => (Nat.not_lt_zero _ t).elim
  | one e h =>
    have l := single_word h
    refine ⟨by rw [code_n,h,l];rfl,?_⟩
    rw [code_n,h,l]
    intro j t
    have : j = 0 := by omega
    subst j
    exact Reads.none (at_one (front:=[]) l)
  | more e r m ih =>
    change Records _ (build (e.val ++ [m+1]))
    rw [build,List.foldl_append]
    exact extend_ok r ih m

def input (e : Expr) : Sheet := (build e.val).cache
theorem input_ok (e : Expr) : Records (code e) (input e) := (build_ok e).cache

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.digit_ok
#print axioms OmegaY.Normalization.Scale.Machine.input_ok
