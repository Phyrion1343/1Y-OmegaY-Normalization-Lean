import cli.Certificate

/- 将此文件与独立源码包的 lakefile.toml 放在同一目录。首次执行 lake build。
   用 lake env lean -s 65536 Y1Cases.lean 检查每条结论。
   最后一步由 Lean 内核归约。若计算资源不足，可以另用 --record 复核 JSON。 -/
namespace Y1Cases
open OneY.Normalization OneY.Numeric
open ZeroY (Expr)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def input1 : Expr := ⟨[1,2,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],by simp [ZeroY.Legal]⟩
def output1 : Expr := ⟨[1,99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998],by simp [ZeroY.Legal]⟩

theorem result1 : Generated output1 ∧ rank output1 = rank input1 ∧
    Machine.normalizeLarge input1 = output1 := by
  apply Y1Check.Certificate.sound (large := true) (base := true) (n := 1)
  decide +kernel

#print axioms result1

end Y1Cases
