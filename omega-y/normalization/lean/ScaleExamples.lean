import ScaleNormalization

/-!
End-to-end checks for the executable. None of the quantified theorems relies on the examples. The original native standardness test is independent of the table code.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion.Dynamics (Expr)
def exampleTest (xs expected : List Nat) : IO Unit := do
  match Bridge.legal xs with
  | .isFalse _ => throw <| IO.userError s!"illegal example {xs}"
  | .isTrue h =>
    let x : Expr := ⟨xs,h⟩
    let out := normalize x
    unless out.val == expected do
      throw <| IO.userError s!"unexpected normalization {xs} ↦ {out.val}"
    let v := isStandard x
    unless (v == (xs == expected)) && (v == standard xs) && standard out.val do
      throw <| IO.userError s!"membership disagreement at {xs}"
    IO.println s!"{xs} ↦ {out.val}"

#eval exampleTest [] []
#eval exampleTest [1] [1]
#eval exampleTest [1,1,4] [1,4]
#eval exampleTest [1,2,5] [1,3]
#eval exampleTest [1,3,4,3] [1,3,4,3]
#eval exampleTest [1,3,10,37] [1,3,10,37]
#eval exampleTest [1,3,10,38] [1,4]
#eval exampleTest [1,4,5,10,4] [1,5,4]
#eval exampleTest [1,4,20,129,140] [1,7,8,4,23,27,10,35,42,32,163,180]

end OmegaY.Normalization.Scale
