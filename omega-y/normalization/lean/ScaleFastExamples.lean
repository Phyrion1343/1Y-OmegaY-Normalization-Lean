import ScaleFast

/-!
Regression tests for the direct, weighted and accelerated evaluation paths. The quantified result is normalizeFast_spec.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion.Dynamics (Expr)
def compareTest (xs expected : List Nat) (unit : Bool := true) : IO Unit := do
  match Bridge.legal xs with
  | .isFalse _ => throw <| IO.userError s!"illegal example {xs}"
  | .isTrue h =>
    let x : Expr := ⟨xs,h⟩
    let out := (normalizeFast x).val
    unless out == expected && (withBudget x 0).val == out &&
        (withBudget x 1).val == out && (!unit || (normalize x).val == out) do
      throw <| IO.userError s!"unexpected normalization {xs} ↦ {out}"
    unless isStandardFast x == (xs == expected) do
      throw <| IO.userError s!"membership disagreement at {xs}"
    IO.println s!"{xs} ↦ {out}"

#eval compareTest [] []
#eval compareTest [1] [1]
#eval compareTest [1,1,1,2] [1,2]
#eval compareTest [1,2,5] [1,3]
#eval compareTest [1,2,1,2,5] [1,3]
#eval compareTest [1,3,2,5,6] [1,3,4]
#eval compareTest [1,3,10,9,28,37] [1,3,10,13,9,28,37]
#eval compareTest [1,3,4,7,8,12,7] [1,4,3,4,8,6,11,12,16,11]
#eval compareTest [1,3,10,14,40,28] [1,18,6]
#eval compareTest [1,4,20,129,140] [1,7,8,4,23,27,10,35,42,32,163,180]
#eval compareTest [1,4,16,64,256,1024,4096,16384] [1,4,16,64,256,1024,4096,16384] false
#eval compareTest [1,3,10,37,145,583,2369,9737] [1,8,98] false

end OmegaY.Normalization.Scale
