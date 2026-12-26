import cli.Certificate
import cli.Lift
import Examples
import TailForm
import DescendantType

/-! # Maximal representatives and ordinal addition in 1-Y -/
namespace OneY.Normalization.OrderExamples
open Machine Numeric
open ZeroY (Expr ExprLt SeqLt)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def w137 : Expr := Examples.w137
def w14 : Expr := Expr.seed 3

theorem standard137 : Generated w137 := by
  apply LiftExample.done
  decide +kernel

theorem strict137 : rank w137 < rank w14 :=
  standard_lt_rank standard137 (.tail 1 (.head (by decide)))

theorem different_types : ¬ Nonempty (properLt w137 ≃r properLt w14) :=
  fun h => strict137.ne ((rank_eq_iff_proper_iso _ _).mpr h)

theorem upper137 (t : Expr) (le : rank t ≤ rank w137) :
    t = w137 ∨ ExprLt t w137 := by
  have h := normalization_upper w137 t le
  rwa [(normalization_fixed _).mpr standard137] at h

theorem from14 : ExpansionPath w14 w137 :=
  (reaches_standard_iff standard137).mpr
    (SeqLt.asymm (show ExprLt w137 w14 from .tail 1 (.head (by decide))))

def w1 : Expr := ⟨[1], by simp [ZeroY.Legal]⟩
def w12 : Expr := Expr.seed 1

theorem absorbs_one : normalizeLarge (concat w1 w12) = w12 := by
  apply (Y1Check.Certificate.sound (s:=concat w1 w12) (t:=w12)
    (large:=false) (base:=false) (n:=1) (by decide +kernel)).2.2

theorem keeps_one : normalizeLarge (concat w12 w1) = concat w12 w1 := by
  change normalizeLarge (appendOne w12) = appendOne w12
  rw [normalization_appendOne,(normalization_fixed w12).mpr ⟨1,.refl _⟩]

theorem sum_order : rank (concat w1 w12) < rank (concat w12 w1) := by
  have a := (normalizeLarge_equal _ _).mp
    (absorbs_one.trans ((normalization_fixed w12).mpr ⟨1,.refl _⟩).symm)
  rw [a]
  change rank w12 < rank (appendOne w12)
  rw [rank_appendOne]
  exact Order.lt_succ _

theorem trailing : (normalizeLarge (withOnes LiftExample.wordA 2)).values =
    [1,3,4,2,5,7,1,1] := by
  rw [normalization_withOnes,LiftExample.normalize1257]
  rfl

#print axioms standard137
#print axioms strict137
#print axioms different_types
#print axioms upper137
#print axioms from14
#print axioms absorbs_one
#print axioms keeps_one
#print axioms sum_order
#print axioms trailing

end OneY.Normalization.OrderExamples
