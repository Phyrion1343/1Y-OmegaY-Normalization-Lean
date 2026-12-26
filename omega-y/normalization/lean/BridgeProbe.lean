import OmegaDomain
import cli.Preview

/-! Native end-to-end computations, with both normalizers' original
definitions (using the proved evaluation identity `expandFast_eq`).
No oracle or assumed compatibility proof is used at run time.
The #eval checks regression data. The quantified statements are in the
imported files. -/
namespace OmegaY.Normalization.Bridge
open Expansion Expansion.Dynamics

def pairTest (s : ZeroY.Expr) (x : Expr) : IO Unit := do
  let r := convert s 40 40
  if r != some x.val then throw (IO.userError s!"Mismatch for {s.values}, got {r}")
  if (encode s).val.val != x.val then throw (IO.userError "Total encoder disagrees")
  if (decode (encode s)).val.values != (OneY.Normalization.Machine.normalizeLarge s).values then
    throw (IO.userError "Total decoder disagrees")
  if (omegaToY x).map (·.values) != some (OneY.Normalization.Machine.normalizeLarge s).values then
    throw (IO.userError "The decision on the native input is wrong")
  if !check s x then throw (IO.userError "The output failed the reverse check")
  for n in [:3] do
    if runValues x.val n != OneY.Normalization.Machine.expandFast (read x) n then
      throw (IO.userError s!"Native branch {n} differs for {x.val}")
  IO.println s!"{s.values} ↔ {x.val}"

#eval pairTest ⟨[],by simp [ZeroY.Legal]⟩ ⟨[],.inl rfl⟩
#eval pairTest ⟨[1],by simp [ZeroY.Legal]⟩ ⟨[1],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,1],by simp [ZeroY.Legal]⟩
  ⟨[1,1],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,3,4,3],by simp [ZeroY.Legal]⟩
  ⟨[1,3,4,3],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,4],by simp [ZeroY.Legal]⟩
  ⟨[1,3,10],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,5],by simp [ZeroY.Legal]⟩
  ⟨[1,3,10,37],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,4,5,6],by simp [ZeroY.Legal]⟩
  ⟨[1,3,10,18,19],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,4,11,3,10,29,36],by simp [ZeroY.Legal]⟩
  ⟨[1,3,10,29,36],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,4,16,64,256],by simp [ZeroY.Legal]⟩
  ⟨[1,3,10,36,136,528],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,2,5,7],by simp [ZeroY.Legal]⟩
  ⟨[1,3,4,2,5,7],by simp [Canonical.Legal]⟩
#eval pairTest ⟨[1,3,4,2,5,7,12,16,12],by simp [ZeroY.Legal]⟩
  ⟨[1,3,4,2,5,7,12,16,12],by simp [Canonical.Legal]⟩

def testInput (x : Expr) (t : Option (List Nat)) : IO Unit := do
  let s := omegaToY x
  if s.map (·.values) != t then throw (IO.userError s!"Wrong conversion for {x.val}")
  IO.println s!"ω-Y {x.val} → {t}"

#eval testInput ⟨[1,4],by simp [Canonical.Legal]⟩ none
#eval testInput ⟨[1,1,4],by simp [Canonical.Legal]⟩ none
#eval testInput ⟨[1,3,10,38],by simp [Canonical.Legal]⟩ none
#eval testInput ⟨[1,2,5],by simp [Canonical.Legal]⟩ (some [1,3])
#eval (normalizeLow ⟨[1,2,5],by simp [Canonical.Legal]⟩).val

#check accepted_iff_y
#check omegaToY_some
#check omegaToY_none
#check OneY.Normalization.Machine.expandFast_eq
#check iso
#check exact_interval
#check small_standard
#check check_iff
#check Low.same_step
#check translator
#check encode_rank
#check decode_rank
#check bounded
#check normalizeLow_eq
end OmegaY.Normalization.Bridge
