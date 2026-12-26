import TallRepeat

/-!
Arbitrarily high finite ω coefficients in the common interval
give ranks cofinal in the order type of all 1-Y expressions.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
open Expansion.Dynamics (Expr diagram diagram_build diagram_normal KeyDimension seed)
open OneY.Normalization (Table code code_n)

theorem two_columns (S : Table) (e : S.n = 2) :
    ∃ m, ∀ T : Table, ∀ {k q i j}, m ≤ k → T k q i j → S.Into T := by
  obtain ⟨m,b⟩ := S.finite
  refine ⟨m,?_⟩
  intro T k q i j l t
  have ij := Table.lt t
  have jn := Table.bound t
  let f (x : Nat) := if x = 0 then i else j
  refine ⟨f,?_,?_,?_⟩
  · intro x _
    unfold f; split <;> omega
  · intro x y u v
    rw [show x = 0 by omega,show y = 1 by omega]
    exact ij
  intro a r x y h g
  have le := Table.le g
  have lt := Table.lt g
  rw [show r = 0 by omega,show x = 0 by omega,show y = 1 by omega]
  exact Table.layer t ((b g).trans_le l)

theorem high_ranks (s : ZeroY.Expr) : ∃ m, ∀ (x : Expr), KeyDimension x 1 →
    ∀ (u : (Frame.ofMountain (diagram x)).Node), Real u →
    m < ((Frame.ofMountain (diagram x)).height u).coeff 1 →
    Bridge.ry s < rank x := by
  let y := ZeroY.Expr.seed (OneY.Numeric.sequenceBound s.values - 1 + 1)
  obtain ⟨m,h⟩ := two_columns (code y) (by rw [code_n]; rfl)
  refine ⟨m,?_⟩
  intro x k u r l
  let F := Frame.ofMountain (diagram x)
  have lt : 1 < F.height u := by
    refine lt_of_le_of_ne (one_le_height (diagram_normal x).toOrdered r) ?_
    intro e
    change m < (F.height u).coeff 1 at l
    rw [← e,show (1:Row).coeff 1 = 0 by decide] at l
    omega
  obtain ⟨v,leg⟩ := father (diagram_normal x) (show Occurs F u.1 (F.height u) from ⟨_,rfl,r,rfl⟩) lt
  obtain ⟨q,t⟩ := trace_of_path (diagram_normal x) (Path.one leg)
  have bit : board (diagram_normal x) ((F.height u).coeff 1) q.val v.val u.1.val :=
    t.bit (k u)
  rw [physical_code x k] at bit
  have b := (h _ l.le bit).le
  rw [Table.code_rank,Table.code_rank] at b
  rw [← Bridge.low_rank x k]
  exact (OneY.Normalization.seed_bound s).trans_le b

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.high_ranks
