import ScaleSplitControl

/-!
A bounded insert pays for a lost high reference. The cutoff travels with the common background.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {A B X : Table} {x r d e : ℕ} {K L : Addr}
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
def Remedy (A B : Table) (r : ℕ) (K : Addr) :=
  ∃ T, Rebase B T (push r 1) (r+1) ∧ Same B T (r+1) ∧
    (∀ {k}, T k r (r+1) → k ≤ K) ∧ A.rho ≤ T.rho

/-- A high active reference pays for the remedy on every descendant
that still has the common background through r. -/
theorem Remedy.strict (h : Remedy A B r K) (w : X.n = x+1) (p : Peak X x L r) (high : K < L)
    (s : Same X B (r+1)) (d : Desc B X) : A.rho < X.rho := by
  obtain ⟨T,b,t,u,a⟩ := h
  let f := push r 1
  have r' := p.left
  have xr : r < X.n := by omega
  obtain ⟨Y,c,m⟩ := b.change xr s
  have l : f (r+1) = r+1+1 := push_right (Nat.le_succ _)
  have v : Same Y T (r+1+1) := by rw [← l];exact m
  have eq : Y.n = X.n+1 := c.width.trans (push_right (Nat.le_of_lt xr))
  have sl : Slide X Y r 1 X.n := c.packed
  have pre := (s.trans t).trans (v.symm.restrict (Nat.le_succ _))
  have e : Y.rho = X.rho := by
    apply split_high p w pre _ _ eq sl
    · intro k i z
      have eq := Slide.early (h:=k) sl xr z
      rw [push_at] at eq
      exact eq.trans (pre (Nat.lt_succ_self _))
    · intro z
      exact high.not_ge (u ((v (Nat.lt_succ_self _)).mp z))
  exact lt_of_le_of_lt a (lt_of_lt_of_eq (c.strict d b m.symm) e)

namespace Scene
variable {P Q : Scene d e} {f : (ℕ → ℕ)}

structure Prepared (P : Scene d e) (r : ℕ) (K : Addr) : Prop where
  proper : Proper P
  shape : K.Valid
  pos : K ≠ .sky
  eq : K.q = r
  early : r < P.m
  low : ∀ ⦃Q : Scene d e⦄ ⦃f : (ℕ → ℕ)⦄ ⦃c : Nat⦄,
    Walk P Q f → Guard Q (K.map f) c → Remedy Q.A Q.B (f r) (K.map f)

theorem Walk.extend (w : Walk P Q f) {R : Scene d e} {g : (ℕ → ℕ)}
    (u : Walk Q R g) : Walk P R (g ∘ f) := by
  induction u with
  | refl => exact w
  | step _ e ih =>
    have q := Walk.step ih e
    exact q

theorem Prepared.walk (t : Prepared P r K) (w : Walk P Q f) : Prepared Q (f r) (K.map f) :=
  by
    have m := w.maps.base.strict
    refine ⟨t.proper.walk w,(Addr.map_valid m).mpr t.shape,((Addr.strict m) (Addr.lt_sky t.pos)).ne,
      by rw [Addr.q_map t.pos,t.eq],by rw [← w.maps.at_m];exact m t.early,?_⟩
    intro R g c u v
    rw [Addr.map_map] at v ⊢
    exact t.low (w.extend u) v

theorem Prepared.move (t : Prepared P r K) (w : Move P Q f) : Prepared Q (f r) (K.map f) :=
  t.walk (.step .refl w)

end Scene

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Remedy.strict
