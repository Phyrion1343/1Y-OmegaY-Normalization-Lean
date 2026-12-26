import ScaleAlgoCopy

/-!
A finite comparison detects every earliest shortest excess. A successful test always gives a genuine excess.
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
def anchor (M : Mat) (m : Nat) := upIndex M m (M m)
def period (M : Mat) (m : Nat) := m - anchor M m
def predicted (M : Mat) (a d t : Nat) := copy M a d (t-d) (M (t-d))

def fails (M : Mat) (a d t : Nat) :=
  (∀ u < t, a+d < u → agree (predicted M a d u) (M u) u) ∧
    ¬dom (M t) (predicted M a d t) t

instance (M : Mat) (a d t : Nat) : Decidable (fails M a d t) := by
  unfold fails;infer_instance

def accepts (M : Mat) (m t : Nat) :=
  0 < m ∧ m < t ∧ fails M (anchor M m) (period M m) t

instance (M : Mat) (m t : Nat) : Decidable (accepts M m t) := by
  unfold accepts;infer_instance

theorem predicted_ok (v : Shows A M n) (l : a < j) (e : t = j+d)
    (z : Slide A B a d (j+1)) (s : Same B A t) (q : t ≤ n) (y : j < n) :
    Reads B t (predicted M a d t) := by
  subst t
  rw [predicted,Nat.add_sub_cancel]
  exact copy_eq z (v.change s q le_rfl) l (v y)

theorem fails_of_over (v : Shows A M n) (f : Over A a d j) (q : j+d < n) :
    fails M a d (j+d) := by
  obtain ⟨B,z,m,b⟩ := f.failed
  refine ⟨?_,fun u => b.not_ge ((dom_iff (v q)
    (predicted_ok v f.start rfl z m q.le (by omega))).mp u)⟩
  intro t y l
  let i := t-d
  have x : a < i := by unfold i;omega
  have t' : t = i+d := by unfold i;omega
  have h := predicted_ok v x t' (z.restrict (by omega)) (m.restrict y.le)
    (by omega) (by omega)
  exact (agree_iff h (v (by omega))).mpr (m.match_col y _)

theorem step_slide (v : Shows A M n) (l : a < j) (z : Slide A A a d j)
    (q : j+d < n) (u : agree (predicted M a d (j+d)) (M (j+d)) (j+d)) :
    Slide A A a d (j+1) := by
  obtain ⟨B,g⟩ := move_last z l
  have r := predicted_ok v l rfl g.slide g.pre q.le (by omega)
  have s := g.pre.column ((agree_iff r (v q)).mp u)
  apply g.slide.target s
  intro i b
  have t := (pushMono a d).monotone (Nat.le_of_lt_succ b)
  rw [push_right l.le] at t
  exact Nat.lt_succ_of_le t

theorem fails_over (v : Shows A M n) (l : a < j) (q : j+d < n)
    (g : 0 < d) (b : Slide A A a d (a+1)) (p : fails M a d (j+d)) :
    Over A a d j := by
  have z : Slide A A a d j := by
    suffices ∀ i, a < i → i ≤ j → Slide A A a d i from this j l le_rfl
    intro i t u
    induction i with
    | zero => omega
    | succ i ih =>
      rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|t
      · exact b
      exact step_slide v t (ih t (by omega)) (by omega) (p.1 _ (by omega) (by omega))
  obtain ⟨B,u⟩ := move_last z l
  have r := predicted_ok v l rfl u.slide u.pre q.le (by omega)
  have y := mt (dom_iff (v q) r).mpr p.2
  refine ⟨g,l,B,u.slide,u.pre,?_⟩
  rcases u.pre.tri with t|t|t
  · exact t
  · exact (y t.symm.dom).elim
  exact (y t.1).elim

theorem accepts_iff (v : Shows A M n) (q : t < n) (f : m < t) (h : Rise A G m K a) :
    accepts M m t ↔ Excess A a m t := by
  have w := h.peak.left
  have z : anchor M m = a := rise_index h (v.restrict (by omega)) (v (by omega))
  rw [accepts,period,z]
  let d := m-a
  have e : t-(m-a)+(m-a) = t := by omega
  constructor
  · rintro ⟨_,_,b⟩
    exact ⟨d,t-d,by unfold d;omega,e,fails_over v (by omega : a < t-(m-a)) (by omega)
      (by omega) h.begin (by rwa [e])⟩
  intro b
  exact ⟨by omega,f,by simpa only [e] using fails_of_over v b.period (by omega)⟩

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.accepts_iff
