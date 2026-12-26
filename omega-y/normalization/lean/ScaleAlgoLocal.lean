import ScaleAlgoTravel

/-!
A failed return can be handled at a later position when the raised seam is reachable from the raised projection prefix. The initial controller always meets this condition.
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
def Admissible (A : Table) (z : Nat × Nat) :=
  ∃ w : Gate A, w.m = z.1 ∧ w.last = z.2

theorem local_gate (v : Blocks A a m t) (o : Ordered A)
    (reach : ∀ {G W : Table} {K J : Addr} {b x : Nat},
      Rise A G m K a → a < x → x ≤ m → t - offset a m t = x →
      Rise A W x J b → Comes G W) : Admissible A (m,t) := by
  obtain ⟨e,G,K,p⟩ := v
  obtain ⟨x,n,l,f,rfl⟩ := offset_exists e.left e.start
  obtain ⟨Z,z⟩ := p.mismatch o e l f
  have s := e.start
  have j := e.bound_end
  obtain ⟨W,J,b,g⟩ := o.rise (by omega : 0 < x) (by omega)
  have h : (A.take (x+(n+1)*(m-a)+1)).take (x+1) = A.take (x+1) := take_take _ (by omega)
  have y := reach p l f (by rw [offset_eq l f,Nat.add_sub_cancel]) g
  exact ⟨⟨G,_,Z,K,a,m,n,x,p.peak,z,rfl,o,p.ordered,W,J,b,⟨g.peak,g.width,g.ordered,
    g.start.trans h.symm⟩,y⟩,rfl,rfl⟩

def initialSite (M : Mat) (n : Nat) :=
  if 1 < n then travel M (n-2) 1 2 else none

theorem initialSite_ok (u : Shows A M A.n) (o : Ordered A) :
    match initialSite M A.n with
    | none => Regular A
    | some z => Admissible A z := by
  unfold initialSite
  by_cases l : 1 < A.n
  · rw [if_pos l]
    obtain ⟨G,K,a,v⟩ := o.rise (Nat.succ_pos _) l
    have f := travel_from u o v (n:=A.n-2) (by omega)
    have g := Standard.short v.ordered v.width.le
    rcases e : travel M (A.n-2) 1 2 with _|⟨m,t⟩
    · rw [e] at f
      exact (g.comes f).regular
    rw [e] at f
    obtain ⟨T,L,r,p,h,b⟩ := f
    apply local_gate ⟨b,_,_,p⟩ o
    intro U W k j c x q _ z _ w
    rcases z.eq_or_lt with rfl|z
    · exact .inl (q.unique w)
    have std : Standard U := (q.unique p).symm ▸ g.comes h
    exact std.regular.reached q.ordered (w.change (q.pre.restrict z)
      (by rw [q.width];omega))
  rw [if_neg l]
  exact Regular.small (A:=A) (by omega)

def headUp (M : Mat) (m : Nat) : Sheet :=
  ⟨m+1,setAt M m (up M m (M m))⟩

theorem raised_ok (u : Shows A M A.n) (p : Rise A G m K a) :
    Records G (headUp M m) := by
  refine ⟨p.width.symm,?_⟩
  rw [p.width]
  have s := u.change p.pre p.bound_col.le le_rfl
  exact s.add (up_column p.peak p.ordered s ((u p.bound_col).change p.same (Nat.lt_succ_self _)))

def relative (M : Mat) (m x : Nat) : Bool :=
  if x = m then true else (travel (headUp M m).cols (m-x) x (x+1)).isNone

theorem relative_ok (u : Shows A M A.n) (p : Rise A G m K a) (l : x ≤ m)
    (w : Rise A W x J b) (e : relative M m x = true) : Comes G W := by
  rcases Nat.eq_or_lt_of_le l with rfl|z
  · exact .inl (p.unique w)
  have g := w.change (p.pre.restrict z) (by rw [p.width];omega)
  have r := travel_from (raised_ok u p).shows p.ordered g (n:=m-x) (by rw [p.width];omega)
  rw [relative,if_neg (Nat.ne_of_lt z),Option.isNone_iff_eq_none] at e
  rw [e] at r
  exact r

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.initialSite_ok
#print axioms OmegaY.Normalization.Scale.Machine.relative_ok
