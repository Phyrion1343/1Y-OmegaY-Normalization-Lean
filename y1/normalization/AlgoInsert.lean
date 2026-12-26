import AlgoTrim
import AlgoSheet

/-! # Constructing a complete split including its terminal correction -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def withRoot (M : Mat) (a : Nat) (h : Label) :=
  setAt M (a+1) (fun i => if i = a then h else M a i)

def expanded (M : Mat) (a : Nat) (h : Label) : Mat :=
  let T := withRoot M a h
  fun j => if j < a+1+1 then T j else copy T a 1 (M (j-1))

theorem first_two (u : Shows A M A.n) (t : Division A B a H g x) :
    Shows B (withRoot M a (key H g)) (a+1+1) := by
  have v := t.high.1.path.bound
  have l := t.left
  apply Shows.set (u.change t.same (by omega))
  intro i b
  dsimp only
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|e
  · rw [if_pos rfl]
    exact reads_key.mpr (division_edge t)
  rw [if_neg (Nat.ne_of_lt e)]
  exact (u (Nat.lt_trans l v) e).shifted (shift_anchor t.slide l e).symm

theorem expanded_ok (u : Shows A M A.n) (t : Division A B a H g x) :
    Shows B (expanded M a (key H g)) (x+1) := by
  have v := t.high.1.path.bound
  have f := first_two u t
  intro j b
  by_cases e : j < a+1+1
  · simp only [expanded,if_pos e];exact f e
  have l : j-1 < x := by omega
  have z : a < j-1 := by omega
  have g' := copy_column (u (Nat.lt_trans l v)) t.slide l z f
  rw [push_right 1 z.le,Nat.sub_add_cancel (by omega : 1 ≤ j)] at g'
  simp only [expanded,if_neg e];exact g'

def lastSplit (M T : Mat) (n a x : Nat) (h : Label) : Col :=
  let y := peak (M x) x
  let m := top (M x) x
  let raw := copy (withRoot M a h) a 1 (M x)
  trim T raw (finalRow a h m) (finalParent M n a x h m y)

theorem lastSplit_ok (u : Shows A M A.n) (o : Ordered A) (t : Division A B a H g x) :
    Column B (x+1) (lastSplit M (expanded M a (key H g)) A.n a x (key H g)) := by
  obtain ⟨K,r,y,s,z,w⟩ := t.ending
  have v := u t.high.1.path.bound
  simp only [lastSplit,v.peak_eq w.old,v.top_eq w.old,final_row t w,final_parent u o t w]
  obtain ⟨Y,l,e⟩ := w.info
  have c := first_two u t
  have g' := c.change (e.trim.pre.symm.restrict (show a+1+1 ≤ x+1 by have := t.left;omega)) le_rfl
  have b := copy_column v l (Nat.lt_succ_self x) t.left g'
  rw [push_right 1 t.left.le] at b
  exact trim_column (expanded_ok u t) e.trim b

def splitFront (M : Mat) (n a x : Nat) (h : Label) : Sheet :=
  let T := expanded M a h
  ⟨x+1+1,setAt T (x+1) (lastSplit M T n a x h)⟩

def splitRow (R : Sheet) (a x : Nat) (h : Label) : Sheet :=
  (R.remove (a+1) (x-a)).paste (a+1) (splitFront R.cols R.n a x h)

variable {R : Sheet}

theorem split_ok (v : Records A R) (o : Ordered A) (t : Division A B a H g x) :
    Records B (splitRow R a x (key H g)) := by
  have n := t.high.1.path.bound
  have l := t.left
  have b := t.width
  let F := B.take (x+1+1)
  have w : F.n = x+1+1 := Nat.min_eq_left (by omega)
  have c : Records F (splitFront R.cols R.n a x (key H g)) := by
    rw [v.len]
    refine ⟨w.symm,?_⟩
    rw [w]
    exact ((expanded_ok v.shows t).set (lastSplit_ok v.shows o t)).change (take_same _ _) le_rfl
  obtain ⟨S,p,q⟩ := t.skipped
  apply (v.remove p).paste c
  refine ⟨by omega,?_,?_⟩
  · rw [w,show x+1+1-(a+1) = x+1-a by omega];exact q
  rw [w]
  exact (take_same _ _).symm

#print axioms split_ok

end OneY.Normalization.Machine
