import AlgoSpacer
import AlgoSelect
import AlgoInsert
import Rewrite

/-! # All executable rewrite branches realize their specified edits -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}

def applySplit (R : Sheet) (f : Frame) (protect : Bool) (c : Nat) (h : Label) :=
  let j := endpoint R.cols R.n c h
  let F := if protect = true ∧ f.spacer R.cols R.n c then f.extraBlock R.cols else f.block R.cols
  (splitRow R c j h).paste (c+1) F

def applyFrame (R : Sheet) (f : Frame) (protect : Bool) :=
  match f.select R.cols R.n with
  | none =>
    let m := f.s.a+1
    (R.remove m (f.start R.cols R.n-m)).paste m (f.block R.cols)
  | some (c,h) => applySplit R f protect c h

def changeAt (R : Sheet) (s : Site) (protect : Bool) :=
  if nextKey R.cols s.a ⊥ = s.h then R.remove s.a s.d
  else applyFrame R (frame R.cols s) protect

variable {R : Sheet} {protect : Bool}

theorem change_active (u : Records A R) (p : Plan w) :
    changeAt R (here w) protect = applyFrame R (view p) protect := by
  have e : nextKey R.cols (here w).a ⊥ ≠ (here w).h :=
    fun b => (inactive u.shows w).mp b p.active
  rw [changeAt,if_neg e,frame_eq u.shows p]

theorem change_divide (u : Records A R) (v : p.Pick c K r) :
    changeAt R (here w) protect = applySplit R (view p) protect c (key K r) := by
  rw [change_active u p,applyFrame,u.len,select_some u.shows v]

theorem change_plain (u : Records A R) (v : p.Plain p.cutAt)
    (e : Ins S A (w.a+1) (p.cutAt-(w.a+1))) (t : Paste S p.F B (w.a+1)) :
    Records B (changeAt R (here w) protect) := by
  rw [change_active u p,applyFrame,u.len,select_none u.shows v]
  simp only [start_eq u.shows p]
  exact (u.remove e).paste (projected_block u.shows p) t

theorem change_ok (u : Records A R) (v : Rewrite w protect W) :
    Records W (changeAt R (here w) protect) := by
  cases v with
  | independent z i =>
    have t : nextKey R.cols (here w).a ⊥ = (here w).h := (inactive u.shows w).mpr z
    rw [changeAt,if_pos t]
    exact u.remove i
  | plain p q i v => exact change_plain u q i v
  | split p h _ e no b =>
    rw [change_divide u h]
    have g := e.checked w.valid
    have t := endpoint_eq u.shows w.valid e.high
    have m := mt (and_congr Iff.rfl (spacer_iff u.shows p)).mp no
    simp only [applySplit,u.len,t,if_neg m]
    exact (split_ok u w.valid g).paste (projected_block u.shows p) b
  | spaced p h _ e z y a' b =>
    rw [change_divide u h]
    have g := e.checked w.valid
    have t := endpoint_eq u.shows w.valid e.high
    have m := And.intro z ((spacer_iff u.shows p).mpr y)
    simp only [applySplit,u.len,t,if_pos m]
    exact (split_ok u w.valid g).paste (extra_block u.shows a') b

#print axioms change_ok

end OneY.Normalization.Machine
