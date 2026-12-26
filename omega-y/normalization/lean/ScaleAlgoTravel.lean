import ScaleAlgoSeek

/-!
Keeping the current controller gives a scan from any raised prefix, including a nonstandard one. The result carries either reachability or a genuine first excess.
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
def travel (M : Mat) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0,_,_ => none
  | n+1,m,t =>
    let a := anchor M m
    let E := predicted M a (m-a) t
    if dom (M t) E t then
      if dom E (M t) t then travel M n m (t+1) else travel M n t (t+1)
    else some (m,t)

def Report (A G : Table) : Option (ℕ × ℕ) → Prop
  | none => Comes A G
  | some (m,t) => ∃ T K a, Rise A T m K a ∧ Comes T G ∧ Excess A a m t

theorem Report.back {y : Option (ℕ × ℕ)} (e : Report A F y) (g : Comes F G) :
    Report A G y := by
  rcases y with _|⟨i,j⟩
  · exact Comes.trans e g
  obtain ⟨T,K,a,h,l,t⟩ := e
  exact ⟨_,_,_,h,l.trans g,t⟩

theorem travel_ok (u : Shows A M A.n) (o : Ordered A)
    (v : Rise A G m K a) (l : m < t)
    (q : A.n = t+n) (y : Ordered Z) (b : A.n ≤ Z.n)
    (s : Same Z A t) (w : Slide Z Z a (m-a) (A.n+1)) (d : Desc Z G) :
    Report A G (travel M n m t) := by
  induction n generalizing t m K a G Z with
  | zero =>
    rw [Nat.add_zero] at q
    have he := take_eq s (q ▸ b) q
    have f := desc_prefix d (show t ≤ Z.n by omega)
    rw [he] at f
    exact (show Comes A G from .inr f)
  | succ n ih =>
    have e : t < A.n := by omega
    have r := seek_predicted u v l e s w
    have h := u e
    rw [travel]
    split
    · next c =>
      have z := (dom_iff h r).mp c
      split
      · next t' =>
        have y' := (dom_iff r h).mp t'
        exact ih v (Nat.lt_succ_of_lt l) (by omega) y b (s.column (y'.antisymm z)) w d
      next t' =>
        have a' : Short A t Z t t := ⟨z,fun k => t' ((dom_iff r h).mpr k.symm.dom)⟩
        obtain ⟨F,k',p',v'⟩ := o.rise (show 0 < t by omega) e
        have d' := v'.below (((take_same Z (t+1)).restrict (Nat.le_succ _)).trans s)
          (Short.change_right a' (take_same _ _)) (y.take _) (Nat.min_eq_left (by omega))
        have g' := d'.trans (show Comes (Z.take (t+1)) G from .inr (desc_prefix d (by omega)))
        obtain ⟨Y,yo,z',s',w',d''⟩ := v'.stream
        exact (ih v' (Nat.lt_succ_self t) (by omega) yo z' s' w' d'').back g'
    next c =>
      have z := mt (dom_iff h r).mpr c
      have a' : Short Z t A t t := by
        rcases s.tri with o|p|o
        · exact o
        · exact (z p.symm.dom).elim
        exact (z o.1).elim
      exact ⟨_,_,_,v,.refl _,(v.overshoot e l w s.symm a').1⟩

theorem travel_from (u : Shows A M A.n) (o : Ordered A)
    (v : Rise A G m K a) (q : A.n = m+1+n) :
    Report A G (travel M n m (m+1)) := by
  obtain ⟨Z,y,b,s,w,d⟩ := v.stream
  exact travel_ok u o v (Nat.lt_succ_self _) q y b s w d

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.travel_from
