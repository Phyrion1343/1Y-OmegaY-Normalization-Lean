import ScaleAlgoSlots

/-!
Exact increment and decrement of a column. The rightmost return identifies the next peak without searching over words.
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
def lowerCol (M : Mat) (x : Nat) (C : Col) : Col :=
  let a := peak C x
  let h := top C
  M a ++ C.filter fun v => decide (a ≤ v.2 ∧ v.1 < h)

def upIndex (M : Mat) (x : ℕ) (C : Col) :=
  last x (fun i => agree (M i) C i)

def lead (M : Mat) (a : ℕ) (k : Addr) (C : Col) : Col :=
  ((M a).filter fun v => decide (v.1 ≤ k)) ++ through (M a) a k ++
    C.filter fun v => decide (a < v.2)

def up (M : Mat) (x : ℕ) (C : Col) : Col :=
  let a := upIndex M x C
  lead M a (nextKey M a C) C

theorem down_column (p : Peak A x k a) (u : Shows A M x) (v : Reads A x C) :
    Reads p.down x (lowerCol M x C) := by
  rw [lowerCol,peak_eq v p,top_eq v p]
  intro h i
  simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,(u p.left).mem,v.mem]
  rcases lt_or_ge i a with t|t
  · simp only [p.left_iff t,t.not_ge,false_and,and_false,or_false]
  simp only [p.right_iff t,show ¬A h i a from fun e => t.not_gt (lt e),false_or,t,
    true_and]

theorem up_index (p : Peak A x k a) (o : Ordered A) (u : Shows A M x)
    (v : Reads p.down x C) : upIndex M x C = a := by
  have t := u.change p.down_same le_rfl le_rfl
  apply last_eq p.left
  · apply (agree_iff (t p.left) v).mpr
    intro g i z
    unfold col
    rw [p.down_same p.left,p.left_iff z]
  exact fun j w e z => w.not_ge (p.max_return o e ((agree_iff (t e) v).mp z))

theorem lead_column (p : Peak A x k a) (u : Shows A M x)
    (v : ∀ ⦃g i⦄, a < i → ((g,i) ∈ C ↔ A g i x)) :
    Reads A x (lead M a k C) := by
  intro g i
  simp only [lead,List.mem_append,List.mem_filter,decide_eq_true_eq,
    (u p.left).mem,through_iff (u p.left) (loc p.bit)]
  rcases lt_trichotomy i a with l|rfl|l
  · simp only [p.before l,l.ne',l.asymm,and_false,false_and,or_false]
  · have z : A g i x ↔ Loc A i g ∧ g ≤ k :=
      ⟨fun t => ⟨loc t,(p.high t).1⟩,fun t => lower p.bit t.1 t.2⟩
    simp only [show ¬A g i i from fun t => (lt_irrefl _) (lt t),
      lt_irrefl,and_false,false_and,or_false,false_or,true_and,z]
  simp only [show ¬A g i a from fun t => l.asymm (lt t),l.ne,l,
    false_and,and_true,false_or,v l]

theorem up_column (p : Peak A x k a) (o : Ordered A) (u : Shows A M x)
    (v : Reads p.down x C) : Reads A x (up M x C) := by
  rw [up,up_index p o u v,raised_label p u v]
  exact lead_column p u fun ⦃_ _⦄ l => v.mem.trans (p.far_iff l)

theorem rise_up (p : Rise A B x k a) (u : Shows A M x) (v : Reads A x C) :
    Reads B x (up M x C) :=
  up_column p.peak p.ordered (u.change p.pre le_rfl le_rfl) (v.change p.same (Nat.lt_succ_self _))

theorem rise_index (p : Rise A B x k a) (u : Shows A M x) (v : Reads A x C) :
    upIndex M x C = a :=
  up_index p.peak p.ordered (u.change p.pre le_rfl le_rfl) (v.change p.same (Nat.lt_succ_self _))

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.up_column
#print axioms OmegaY.Normalization.Scale.Machine.down_column
