import ScaleAlgoFold

/-!
A finite prefix of shortcuts followed by the proven well-founded core. The budget never truncates computation or changes a result.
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
def protectedPass (R : Sheet) : Option Sheet :=
  (detect R.cols R.n).map fun z => coreAt R z.1 z.2

theorem protectedPass_eq (v : State) : protectedPass v.raw = core v.raw := by
  obtain ⟨A,u,o⟩ := v.valid
  simp only [protectedPass,core,u.len,detect_eq u.shows o]

def protectedLoop (s : State) : Sheet :=
  match h : protectedPass s.raw with
  | none => s.raw
  | some _ => protectedLoop (advance s ((protectedPass_eq s).symm.trans h))
termination_by s
decreasing_by exact decreases s _

theorem protectedLoop_eq (s : State) : protectedLoop s = run s := by
  induction s using states_wf.induction with
  | h s ih =>
    rw [protectedLoop,run]
    split
    · next e =>
      split
      · rfl
      next z => rw [protectedPass_eq,z] at e;contradiction
    next X e =>
      have h := (protectedPass_eq s).symm.trans e
      rw [ih _ (decreases s h)]
      split
      · next z => rw [z] at h;contradiction
      next Y z =>
        obtain rfl := Option.some.inj (h.symm.trans z)
        rfl

def fastPass (R : Sheet) : Option Sheet :=
  match initialSite R.cols R.n with
  | none => none
  | some (m,t) =>
    match contract R with
    | some T => some T
    | none => some (fastChange R m t)

theorem fastPass_ok (u : Records A R') (o : Ordered A) :
    match fastPass R' with
    | none => Regular A
    | some T => ∃ B, Edit A B ∧ Records B T := by
  have g := initialSite_ok u.shows o
  rw [fastPass,u.len]
  rcases h : initialSite R'.cols A.n with _|⟨m,t⟩
  · rw [h] at g
    exact g
  rw [h] at g
  cases z : contract R' with
  | none => exact fastChange_ok u o g
  | some W => exact contract_ok u o z

def fastAdvance (s : State) (h : fastPass s.raw = some R') : State where
  raw := R'.cache
  valid := by
    obtain ⟨A,u,o⟩ := s.valid
    have z := fastPass_ok u o
    rw [h] at z
    obtain ⟨B,e,v⟩ := z
    exact ⟨B,v.cache,e.change.choose_spec.valid⟩

def accelerated : ℕ → State → Sheet
  | 0,s => protectedLoop s
  | n+1,s => match h : fastPass s.raw with
    | none => s.raw
    | some _ => accelerated n (fastAdvance s h)

theorem accelerated_ok (n : Nat) (s : State) (e : Expr) (u : Records A s.raw)
    (g : Edits (code e) A) : Records (code (normal e)) (accelerated n s) := by
  induction n generalizing s A with
  | zero => rw [accelerated,protectedLoop_eq];exact run_ok _ _ u g
  | succ n ih =>
    have o := (g.preserve (code_order e)).1
    have z := fastPass_ok u o
    rw [accelerated]
    split
    · next h =>
      rw [h] at z
      have b := g.normal (fun q => (CoreStep.exists_iff o).mp q z)
      rwa [←b]
    next X h =>
      rw [h] at z
      obtain ⟨B,b,v⟩ := z
      exact ih _ v.cache (g.tail b)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.protectedLoop_eq
#print axioms OmegaY.Normalization.Scale.Machine.fastPass_ok
#print axioms OmegaY.Normalization.Scale.Machine.accelerated_ok
