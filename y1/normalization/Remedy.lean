import HighAt
import SplitControl
import Walk

/-! # Paying for an isolated loss of a high reference -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X : Table} {x r K g d e : Nat}

/-- Every probe is a genuine finite descent. -/
theorem probe_desc (l : 0 < A.n) (n : Nat) : Desc (A.probe n) A := by
  induction n generalizing A with
  | zero =>
    rw [probe]
    have op := opened l
    generalize A.front = X at op ⊢
    generalize A.keep = U at op
    cases op with
    | pop w _ => exact .single (goes_take w)
    | copy w p => exact p.desc w
  | succ n ih =>
    rw [probe]
    have op := opened l
    have d := ih op.remains
    generalize A.front = X at op
    generalize A.keep = U at op d ⊢
    cases op with
    | pop => exact d
    | copy w _ v =>
      cases d with
      | single e => exact .single (v.shift_step w e)
      | tail b e => exact .tail b (v.shift_step w e)

/-- One column, attached at r, with no connection to r on a level
above K. Such a column suffices in the exceptional loss case. -/
def Remedy (A B : Table) (r K : Nat) :=
  ∃ T, Rebase B T (Stretch.shift r 1) (r+1) ∧ Same B T (r+1) ∧
    (∀ {k q}, T k q r (r+1) → k ≤ K) ∧ A.rho ≤ T.rho

/-- A high active reference pays for the remedy on every descendant
that still has the common background through r. -/
theorem Remedy.strict (h : Remedy A B r K) (w : X.n = x+1) (p : Peak X x (K+1) g r)
    (s : Same X B (r+1)) (d : Desc B X) : A.rho < X.rho := by
  obtain ⟨T,b,t,u,a⟩ := h
  let f := Stretch.shift r 1
  have r' := p.left
  have xr : r < X.n := by omega
  obtain ⟨Y,c,m⟩ := b.change xr s
  have l : f (r+1) = r+1+1 := push_right _ (Nat.le_succ _)
  have v : Same Y T (r+1+1) := by rw [← l];exact m
  have eq : Y.n = X.n+1 := c.width.trans (push_right _ (Nat.le_of_lt xr))
  have sl : Slide X Y r 1 X.n := c.packed
  have pre := (s.trans t).trans (v.symm.restrict (Nat.le_succ _))
  have e : Y.rho = X.rho := by
    apply split_high p w pre _ _ eq sl
    · intro k q i z
      exact (shift_anchor sl xr z).trans (pre (Nat.lt_succ_self _))
    · intro z
      have := u ((v (Nat.lt_succ_self _)).mp z)
      omega
  exact lt_of_le_of_lt a (lt_of_lt_of_eq (c.strict d b m.symm) e)

namespace Scene
variable {P Q : Scene d e} {f : Stretch}

structure Prepared (P : Scene d e) (r K : Nat) : Prop where
  proper : Proper P
  early : r < P.m
  low : ∀ ⦃Q : Scene d e⦄ ⦃f : Stretch⦄ ⦃c : Nat⦄,
    Walk P Q f → Guard Q (f r) K c → Remedy Q.A Q.B (f r) K

theorem Walk.extend (w : Walk P Q f) {R : Scene d e} {g : Stretch}
    (u : Walk Q R g) : Walk P R (g.comp f) := by
  induction u with
  | refl => exact w
  | step _ e ih =>
    have q := Walk.step ih e
    exact q

theorem Prepared.walk (t : Prepared P r K) (w : Walk P Q f) : Prepared Q (f r) K :=
  ⟨t.proper.walk w,by rw [← w.maps.at_m];exact f.strict t.early,
    fun ⦃_ _ _⦄ z j => t.low (w.extend z) j⟩

theorem Prepared.move (t : Prepared P r K) (w : Move P Q f) : Prepared Q (f r) K :=
  t.walk (.step .refl w)

end Scene

end OneY.Normalization.Table
