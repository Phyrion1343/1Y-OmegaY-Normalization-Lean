import ScaleAlgoDecode

/-!
From numeral lists to the well-founded loop and back. The legality proof and all existential witnesses are erased.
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
def initial (e : Expr) : State :=
  ⟨input e,_,input_ok e,code_order e⟩

def digits (e : Expr) : List Nat :=
  (run (initial e)).read

theorem digits_ok (e : Expr) : digits e = (normal e).val :=
  (run_ok (initial e) e (input_ok e) .refl).read

def result (e : Expr) : Expr :=
  ⟨digits e,by rw [digits_ok]; exact (normal e).property⟩

theorem result_eq (e : Expr) : result e = normal e := Subtype.ext (digits_ok e)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.digits_ok
#print axioms OmegaY.Normalization.Scale.Machine.result_eq
