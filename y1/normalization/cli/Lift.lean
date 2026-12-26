import cli.Preview

/-! # Kernel-checked examples of lifting and a width-increasing normalization -/
namespace OneY.Normalization.LiftExample
open Machine Numeric Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def wordA : Expr := ⟨[1,2,5,7],by simp [ZeroY.Legal]⟩
def wordB : Expr := ⟨[1,3,2,5,7],by simp [ZeroY.Legal]⟩
def wordC : Expr := ⟨[1,3,4,2,5,7],by simp [ZeroY.Legal]⟩
def wordD : Expr := ⟨[1,3,4,3],by simp [ZeroY.Legal]⟩

def once (s : Expr) := (fastPass (input s)).map fun R => decode R.cols R.n

theorem change_rank {s t : Expr} (h : once s = some t.values) : rank t = rank s := by
  have v := fast_ok (input_ok s) (code_ordered s)
  unfold once at h
  cases e : fastPass (input s) with
  | none => rw [e] at h; contradiction
  | some R =>
    rw [e] at v
    rw [e,Option.map_some] at h
    obtain ⟨B,g,w⟩ := v
    have x : Edits (code s) B := .tail .refl g
    obtain ⟨o,b⟩ := x.preserve (code_ordered s)
    obtain ⟨u,rfl⟩ := o.represent
    rw [w.len,code_n,decode_ok w.shows] at h
    have et := Expr.ext (Option.some.inj h)
    rw [← et,← code_rank,← code_rank]
    exact b

theorem done {s : Expr} (h : once s = none) : Generated s := by
  have v := fast_ok (input_ok s) (code_ordered s)
  unfold once at h
  cases e : fastPass (input s) with
  | none =>
    rw [e] at v
    exact (return_iff s).mp v
  | some R => rw [e] at h;contradiction

set_option maxHeartbeats 2000000

theorem keep_branch : once wordA = some wordB.values := by decide +kernel
theorem handle_lift : once wordB = some wordC.values := by decide +kernel
theorem reached : once wordC = none := by decide +kernel

theorem normalize1257 : normalizeLarge wordA = wordC := by
  apply (normalizeLarge_iff _ _).mpr
  exact ⟨done reached,(change_rank handle_lift).trans (change_rank keep_branch)⟩

theorem standard1343 : Generated wordD := by
  apply done
  decide +kernel

theorem lifted_example : (expand wordD 2).values = [1,3,4,2,5,9,4,9,18] := by
  rw [← expandFast_eq]
  decide +kernel

def w133 : Expr := ⟨[1,3,3],by simp [ZeroY.Legal]⟩
def w1342565 : Expr := ⟨[1,3,4,2,5,6,5],by simp [ZeroY.Legal]⟩
def wHigh : Expr := ⟨[1,3,4,2,5,7,12,16,12],by simp [ZeroY.Legal]⟩

theorem inherited133 : (expand w133 4).values = [1,3,2,5,4,9,8,17,16,33] := by
  rw [← expandFast_eq]
  decide +kernel

theorem standard1342565 : Generated w1342565 := by
  apply done
  decide +kernel

theorem compare1342565 :
    (expand w1342565 2).values = [1,3,4,2,5,6,4,9,10,8,17,18] := by
  rw [← expandFast_eq]
  decide +kernel

/-- The two expressions mentioned in the lifting example have different ranks. -/
theorem strict_comparison : rank w1342565 < rank wordD := by
  apply (generated_rank_lt standard1342565 standard1343).mpr
  exact ZeroY.SeqLt.tail 1 (.tail 3 (.tail 4 (.head (by decide))))

theorem standard_high : Generated wHigh := by
  apply done
  decide +kernel

theorem higher_lift :
    (expand wHigh 1).values = [1,3,4,2,5,7,12,16,11,20,28] := by
  rw [← expandFast_eq]
  decide +kernel

end OneY.Normalization.LiftExample
