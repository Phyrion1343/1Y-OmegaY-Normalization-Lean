import cli.History

/-! # Checking an individual normalization with an explicit finite step count

This form avoids reducing the proof of well-foundedness in a concrete
kernel computation. Failure includes a wrong count. Every input has a
successful certificate, independently of the chosen integer codec.
-/
namespace Y1Check.Certificate
open OneY.Normalization OneY.Numeric OneY.Normalization.Machine
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def encode (large : Bool) (s : Expr) (budget : Nat) : State :=
  if large then startFast s budget else initial s budget

def readout (large : Bool) (u : Sheet) : List Nat :=
  if large then decodeFast u.cols u.n else decode u.cols u.n

def follow (large : Bool) : Nat → State → Option (List Nat)
  | 0,s =>
    match accelerated.tick s with
    | none => some (readout large s.raw)
    | some _ => none
  | n+1,s =>
    match h : accelerated.tick s with
    | none => none
    | some _ => follow large n (accelerated.advance s h)

/-- Check the answer using only finite reductions on the supplied data. -/
def check (large base : Bool) (n : Nat) (s t : Expr) : Bool :=
  let budget := if base then 0 else 2048+64*length s
  follow large n (encode large s budget) == some t.values

theorem follow_iff (large : Bool) (n : Nat) (s : State) (xs : List Nat) :
    follow large n s = some xs ↔ n = (history accelerated s).length ∧
      readout large (accelerated.run s) = xs := by
  induction n generalizing s with
  | zero =>
    rw [follow,history,Driver.run]
    split
    · rename_i e
      split
      · split
        · simp
        rename_i _ f
        cases e.symm.trans f
      rename_i _ f
      cases e.symm.trans f
    rename_i _ e
    split
    · rename_i f
      cases e.symm.trans f
    simp
  | succ n ih =>
    rw [follow,history,Driver.run]
    split
    · rename_i e
      split
      · simp
      rename_i _ f
      cases e.symm.trans f
    rename_i _ e
    split
    · rename_i f
      cases e.symm.trans f
    rename_i _ f
    obtain rfl := Option.some.inj (f.symm.trans e)
    split
    · rename_i f
      cases e.symm.trans f
    rename_i _ f
    obtain rfl := Option.some.inj (f.symm.trans e)
    rw [ih,List.length_cons,Nat.succ_inj]

theorem check_iff (large base : Bool) (n : Nat) (s t : Expr) :
    check large base n s t = true ↔
      n = (logOf base s).length ∧ IsNormalForm s t := by
  have same (k : Nat) : encode large s k = initial s k := by simp [encode,startFast_eq]
  have dig (k : Nat) : readout large (accelerated.run (initial s k)) = (normalForm s).values := by
    simp only [readout,decodeFast_eq,ite_self]
    exact Driver.digits_ok _ _ _
  simp only [check,beq_iff_eq,follow_iff,same,dig,logOf,startFast_eq]
  rw [← normalForm_eq_iff]
  exact and_congr_right' ⟨Expr.ext,fun e => congrArg Expr.values e⟩

theorem sound {large base : Bool} {n : Nat} {s t : Expr}
    (h : check large base n s t = true) :
    Generated t ∧ rank t = rank s ∧ normalizeLarge s = t := by
  have spec := ((check_iff _ _ _ _ _).mp h).2
  exact ⟨spec.1,spec.2,(normalizeLarge_iff _ _).mpr spec⟩

theorem complete (large base : Bool) (s : Expr) :
    ∃ n, check large base n s (normalizeLarge s) = true :=
  ⟨_,(check_iff _ _ _ _ _).mpr ⟨rfl,normalizeLarge_spec s⟩⟩

end Y1Check.Certificate
