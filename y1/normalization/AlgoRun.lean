import AlgoState
import AlgoCodec

/-! # The executable normalizer returns the unique standard representative -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}
variable {R U : Sheet} {protect : Bool}

open ZeroY (Expr)

theorem Driver.run_ok (d : Driver) (s : State) (e : Expr)
    (u : Records A s.raw) (g : Edits (code e) A) : Records (code (normalForm e)) (d.run s) := by
  induction s using states_wf.induction generalizing A with
  | h s ih =>
    have o := (g.preserve (code_ordered e)).1
    rw [Driver.run]
    split
    · rename_i z
      have y := d.finished s u o z
      have b := g.normal (fun h => (CoreStep.exists_iff o).mp h y)
      rwa [←b]
    rename_i R z
    obtain ⟨B,v,_,t⟩ := d.progress s u o z
    apply ih _ (d.decreases s z) _ (g.tail t)
    change Records B R.cache
    rwa [Sheet.cache_eq]

def input (e : Expr) : Sheet :=
  let raw := build e (length e)
  ⟨length e,(freeze raw.1 (length e)).get⟩

theorem input_ok (e : Expr) : Records (code e) (input e) := ⟨rfl,encode_ok e⟩

def initial (e : Expr) (n : Nat) : State :=
  ⟨n,input e,_,input_ok e,code_ordered e⟩

def Driver.digits (d : Driver) (e : Expr) (n : Nat) : List Nat :=
  let out := d.run (initial e n)
  decode out.cols out.n

theorem Driver.digits_ok (d : Driver) (e : Expr) (n : Nat) :
    d.digits e n = (normalForm e).values := by
  have b := d.run_ok (initial e n) e (input_ok e) .refl
  simp only [Driver.digits,b.len,code_n]
  exact decode_ok b.shows

/-- The proof of legality is erased. The computed values come from
the scanner, rewrite loop and mass profiles, with no choice operator. -/
def Driver.result (d : Driver) (e : Expr) (n : Nat) : Expr :=
  ⟨d.digits e n,by rw [d.digits_ok];exact (normalForm e).legal⟩

theorem Driver.result_eq (d : Driver) (e : Expr) (n : Nat) :
    d.result e n = normalForm e := ZeroY.Expr.ext (d.digits_ok e n)

def coreNormalize (e : Expr) := basic.result e 0

theorem coreNormalize_spec (e : Expr) : IsNormalForm e (coreNormalize e) :=
  (normalForm_eq_iff _ _).mp (basic.result_eq e 0).symm

#print axioms Driver.result_eq
#print axioms coreNormalize_spec

end OneY.Normalization.Machine
