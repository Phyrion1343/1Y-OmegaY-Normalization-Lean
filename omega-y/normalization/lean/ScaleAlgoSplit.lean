import ScaleAlgoLast

/-!
Dividing a row with a corrected last column and transporting the rest by a single insertion.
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
def splitFront (M : Mat) (n a x : ℕ) (H : Addr) : Sheet :=
  let O := duplicate M a H x
  ⟨x+1+1,setAt O (x+1) (adjust M O n a x)⟩

def splitRow (R : Sheet) (a x : ℕ) (H : Addr) : Sheet :=
  (R.remove (a+1) (x-a)).paste (a+1) (splitFront R.cols R.n a x H)

theorem split_len (s : Division A B a H x) :
    (B.take (x+1+1)).n = x+1+1 := by
  change min _ B.n = _
  have := s.size
  rw [s.width,min_eq_left (by omega)]

theorem splitFront_ok (u : Shows A M A.n) (s : Division A B a H x) :
    Records (B.take (x+1+1)) (splitFront M A.n a x H) := by
  refine ⟨(split_len s).symm,?_⟩
  rw [split_len s]
  have z := (duplicate_ok u s s.left le_rfl).add (split_col u s)
  exact z.change (take_same _ _) le_rfl le_rfl

theorem split_ok (u : Records A R') (s : Division A B a H x) :
    Records B (splitRow R' a x H) := by
  obtain ⟨S,e,t⟩ := s.skipped
  have h := s.left
  have w : Paste S (B.take (x+1+1)) B (a+1) :=
    ⟨by rw [split_len s]; omega,by rw [split_len s,show x+1+1-(a+1)=x+1-a by omega];exact t,
      by rw [split_len s];exact (take_same _ _).symm⟩
  rw [splitRow,u.len]
  exact (u.remove e).paste (splitFront_ok u.shows s) w

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.split_ok
