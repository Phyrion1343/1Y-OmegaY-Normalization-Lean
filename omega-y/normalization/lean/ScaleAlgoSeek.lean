import ScaleAlgoCursor

/-!
The first mismatch found by a single left-to-right scan is exactly the earliest failed return, including among all noncurrent controllers.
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
theorem seek_prefix (g : Standard G) (d : Desc Z G) (l : t ≤ A.n) (r : t ≤ Z.n)
    (s : Same Z A t) : Standard (A.take t) := by
  have he : A.take t = Z.take t := by
    apply Table.ext
    · rw [take_n,take_n];omega
    intro h i j h'
    rw [take_n] at h'
    exact (((take_same _ _).trans s.symm).trans (take_same _ _).symm) (lt_min_iff.mp h').1
  rw [he];exact g.comes (.inr (desc_prefix d r))

theorem seek_eq (u : Shows A M A.n) (o : Ordered A)
    (v : Rise A G m K a) (g : Standard G) (l : m < t)
    (q : A.n = t+n) (y : Ordered Z) (b : A.n ≤ Z.n)
    (s : Same Z A t) (w : Slide Z Z a (m-a) (A.n+1)) (d : Desc Z G) :
    seek M n m t = column M A.n := by
  induction n generalizing t m K a G Z with
  | zero =>
    rw [seek]
    rw [Nat.add_zero] at q
    have r := seek_prefix g d (by omega) (by omega) s
    unfold column
    have p := no_choice_before u o (show t ≤ A.n by omega) r
    rw [q,first_miss p]
  | succ n ih =>
    have e : t < A.n := by omega
    have r := seek_predicted u v l e s w
    have h := u e
    rw [seek]
    split
    · next c =>
      have z := (dom_iff h r).mp c
      split
      · next t' =>
        have y' := (dom_iff r h).mp t'
        exact ih v g (Nat.lt_succ_of_lt l) (by omega) y b (s.column (y'.antisymm z)) w d
      next t' =>
        have a' : Short A t Z t t := ⟨z,fun k => t' ((dom_iff r h).mpr k.symm.dom)⟩
        obtain ⟨F,k',p',v'⟩ := o.rise (show 0 < t by omega) e
        have d' := v'.below (((take_same Z (t+1)).restrict (Nat.le_succ _)).trans s)
          (Short.change_right a' (take_same _ _)) (y.take _) (Nat.min_eq_left (by omega))
        have g' := (g.comes (B:=Z.take (t+1)) (.inr (desc_prefix d (by omega)))).comes d'
        obtain ⟨Y,yo,z',s',w',d''⟩ := v'.stream
        exact ih v' g' (Nat.lt_succ_self t) (by omega) yo z' s' w' d''
    next c =>
      have z := mt (dom_iff h r).mpr c
      have a' : Short Z t A t t := by
        rcases s.tri with o|p|o
        · exact o
        · exact (z p.symm.dom).elim
        exact (z o.1).elim
      have f := v.overshoot e l w s.symm a'
      have valid := seek_prefix g d e.le (e.le.trans b) s
      symm
      exact first_eq e (fun p => ((choice_none u o e).mp p) ⟨_,_,f⟩)
        (no_choice_before u o e.le valid)

theorem cursor_eq (u : Shows A M A.n) (o : Ordered A) :
    cursor M A.n = column M A.n := by
  unfold cursor
  split
  · next h =>
    obtain ⟨F,K,p,v⟩ := o.rise (Nat.succ_pos _) h
    obtain ⟨Y,y,b,s,w,d⟩ := v.stream
    have g := Standard.short v.ordered v.width.le
    exact seek_eq u o v g (Nat.lt_succ_self _) (by omega) y b s w d
  next h =>
    have e : (A.take A.n).n ≤ 2 := by rw [take_n];omega
    exact (first_miss (no_choice_before u o le_rfl (Standard.short (o.take _) e))).symm

theorem detect_eq (u : Shows A M A.n) (o : Ordered A) :
    detect M A.n = locate M A.n := by
  rw [detect,cursor_eq u o];rfl

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.cursor_eq
#print axioms OmegaY.Normalization.Scale.Machine.detect_eq
