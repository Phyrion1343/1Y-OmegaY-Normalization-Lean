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

def input1 : Expr := ⟨[],by simp [ZeroY.Legal]⟩
def output1 : Expr := ⟨[],by simp [ZeroY.Legal]⟩

theorem result1 : Generated output1 ∧ rank output1 = rank input1 ∧
    Machine.normalizeLarge input1 = output1 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 0)
  decide +kernel

#print axioms result1

def input2 : Expr := ⟨[1],by simp [ZeroY.Legal]⟩
def output2 : Expr := ⟨[1],by simp [ZeroY.Legal]⟩

theorem result2 : Generated output2 ∧ rank output2 = rank input2 ∧
    Machine.normalizeLarge input2 = output2 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 0)
  decide +kernel

#print axioms result2

def input3 : Expr := ⟨[1,1],by simp [ZeroY.Legal]⟩
def output3 : Expr := ⟨[1,1],by simp [ZeroY.Legal]⟩

theorem result3 : Generated output3 ∧ rank output3 = rank input3 ∧
    Machine.normalizeLarge input3 = output3 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 0)
  decide +kernel

#print axioms result3

def input4 : Expr := ⟨[1,2,5],by simp [ZeroY.Legal]⟩
def output4 : Expr := ⟨[1,3],by simp [ZeroY.Legal]⟩

theorem result4 : Generated output4 ∧ rank output4 = rank input4 ∧
    Machine.normalizeLarge input4 = output4 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 1)
  decide +kernel

#print axioms result4

def input5 : Expr := ⟨[1,2,5,1,1],by simp [ZeroY.Legal]⟩
def output5 : Expr := ⟨[1,3,1,1],by simp [ZeroY.Legal]⟩

theorem result5 : Generated output5 ∧ rank output5 = rank input5 ∧
    Machine.normalizeLarge input5 = output5 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 1)
  decide +kernel

#print axioms result5

def input6 : Expr := ⟨[1,2,4,8,17],by simp [ZeroY.Legal]⟩
def output6 : Expr := ⟨[1,3],by simp [ZeroY.Legal]⟩

theorem result6 : Generated output6 ∧ rank output6 = rank input6 ∧
    Machine.normalizeLarge input6 = output6 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 3)
  decide +kernel

#print axioms result6

def input7 : Expr := ⟨[1,3,5,8],by simp [ZeroY.Legal]⟩
def output7 : Expr := ⟨[1,3,6],by simp [ZeroY.Legal]⟩

theorem result7 : Generated output7 ∧ rank output7 = rank input7 ∧
    Machine.normalizeLarge input7 = output7 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 1)
  decide +kernel

#print axioms result7

def input8 : Expr := ⟨[1,3,4,3],by simp [ZeroY.Legal]⟩
def output8 : Expr := ⟨[1,3,4,3],by simp [ZeroY.Legal]⟩

theorem result8 : Generated output8 ∧ rank output8 = rank input8 ∧
    Machine.normalizeLarge input8 = output8 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 0)
  decide +kernel

#print axioms result8

def input9 : Expr := ⟨[1,3,4,2,5,6,5],by simp [ZeroY.Legal]⟩
def output9 : Expr := ⟨[1,3,4,2,5,6,5],by simp [ZeroY.Legal]⟩

theorem result9 : Generated output9 ∧ rank output9 = rank input9 ∧
    Machine.normalizeLarge input9 = output9 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 0)
  decide +kernel

#print axioms result9

def input10 : Expr := ⟨[1,3,4,2,5,7,12,16,12],by simp [ZeroY.Legal]⟩
def output10 : Expr := ⟨[1,3,4,2,5,7,12,16,12],by simp [ZeroY.Legal]⟩

theorem result10 : Generated output10 ∧ rank output10 = rank input10 ∧
    Machine.normalizeLarge input10 = output10 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 0)
  decide +kernel

#print axioms result10

def input11 : Expr := ⟨[1,2,5,7],by simp [ZeroY.Legal]⟩
def output11 : Expr := ⟨[1,3,4,2,5,7],by simp [ZeroY.Legal]⟩

theorem result11 : Generated output11 ∧ rank output11 = rank input11 ∧
    Machine.normalizeLarge input11 = output11 := by
  apply Y1Check.Certificate.sound (large := false) (base := false) (n := 2)
  decide +kernel

#print axioms result11

end Y1Cases
