import ScaleAlgoSplit

/-!
Computable implementation of all cases of a protected or unprotected rewrite.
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
def applySplit (R : Sheet) (f : Panel) (protect : Bool) (c : Nat) (h : Addr) :=
  let j := endpoint R.cols R.n c h
  let F := if protect = true ∧ f.spacer R.cols R.n c then f.extraBlock R.cols else f.block R.cols
  (splitRow R c j h).paste (c+1) F

def applyPanel (R : Sheet) (f : Panel) (protect : Bool) :=
  match f.select R.cols R.n with
  | none =>
    let m := f.s.a+1
    (R.remove m (f.start R.cols R.n-m)).paste m (f.block R.cols)
  | some (c,h) => applySplit R f protect c h

def changeAt (R : Sheet) (s : Site) (protect : Bool) :=
  if linked (R.cols s.m) s.a then applyPanel R (panel R.cols s) protect
  else R.remove s.a s.d

variable {R : Sheet} {protect : Bool}

theorem change_active (u : Records A R) (p : Plan w) :
    changeAt R (here w) protect = applyPanel R (view p) protect := by
  have e : linked (R.cols (here w).m) (here w).a := (active_iff u.shows w).mpr p.active
  rw [changeAt,if_pos e,panel_eq u.shows p]

theorem change_divide (u : Records A R) (v : p.Pick c K) :
    changeAt R (here w) protect = applySplit R (view p) protect c K := by
  rw [change_active u p,applyPanel,u.len,select_some u.shows v]

theorem change_plain (u : Records A R) (v : p.Plain p.cutAt)
    (e : Ins S A (w.a+1) (p.cutAt-(w.a+1))) (t : Paste S p.F B (w.a+1)) :
    Records B (changeAt R (here w) protect) := by
  rw [change_active u p,applyPanel,u.len,select_none u.shows v]
  simp only [start_eq u.shows p]
  exact (u.remove e).paste (projected_block u.shows p) t

theorem change_ok (u : Records A R) (v : Rewrite w protect W) :
    Records W (changeAt R (here w) protect) := by
  cases v with
  | independent z i =>
    have t : ¬ linked (R.cols (here w).m) (here w).a := mt (active_iff u.shows w).mp z
    rw [changeAt,if_neg t]
    exact u.remove i
  | plain p q i v => exact change_plain u q i v
  | split p h _ e no b =>
    rw [change_divide u h]
    have g := e.checked w.valid
    have t := endpoint_eq u.shows e.high
    have m := mt (and_congr Iff.rfl (spacer_iff u.shows p)).mp no
    simp only [applySplit,u.len,t,if_neg m]
    exact (split_ok u g).paste (projected_block u.shows p) b
  | spaced p h _ e z y a' b =>
    rw [change_divide u h]
    have g := e.checked w.valid
    have t := endpoint_eq u.shows e.high
    have m := And.intro z ((spacer_iff u.shows p).mpr y)
    simp only [applySplit,u.len,t,if_pos m]
    exact (split_ok u g).paste (extra_block u.shows a') b



end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.change_ok
