import ScaleAlgoReach

/-!
Extracting all data of a controller and its projected prefix from the chosen columns.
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
structure Site where
  a : Nat
  m : Nat
  d : Nat
  x : Nat
  h : Addr
  deriving Repr

abbrev Site.tip (s : Site) := s.x+s.d
abbrev Site.base (s : Site) := s.a+s.d

def offset (a m t : Nat) := (t-(a+1))/(m-a)*(m-a)

def site (M : Mat) (m t : Nat) : Site :=
  let a := anchor M m
  let d := offset a m t
  ⟨a,m,d,t-d,nextKey M a (M m)⟩

def here (w : Gate A) : Site := ⟨w.a,w.m,w.d,w.x,w.H⟩

theorem offset_eq (l : a < x) (w : x ≤ m) (n : Nat) :
    offset a m (x+n*(m-a)) = n*(m-a) := by
  have b : 0 < m-a := by omega
  have c : x+n*(m-a)-(a+1) = x-(a+1)+n*(m-a) := by omega
  rw [offset,c,Nat.add_mul_div_right _ _ b,Nat.div_eq_of_lt (by omega : x-(a+1) < m-a),
    Nat.zero_add]

theorem gate_rise (w : Gate A) : Table.Rise A w.G w.m w.H w.a := by
  have s : Same A w.root.down (w.m+1) :=
    (w.start.restrict (Nat.succ_le_succ w.controlling.le)).trans w.clash.front
  refine ⟨w.root,w.clash.origin,w.generator,?_⟩
  have e := s.cuts (w.controlling.trans w.size) w.root.down_n.ge
  rw [take_long w.root.down_n.le] at e
  exact e.symm

theorem site_eq (u : Shows A M A.n) (w : Gate A) :
    site M w.m w.last = here w := by
  have g := gate_rise w
  have c := u.restrict g.bound_col.le
  have q : anchor M w.m = w.a := rise_index g c (u g.bound_col)
  have z : offset w.a w.m w.last = w.d := offset_eq w.cut w.stop (w.n+1)
  have y := raised_label w.root (c.change g.pre le_rfl le_rfl)
    ((u g.bound_col).change g.same (Nat.lt_succ_self _))
  simp only [site,here,q,z,y,Gate.last,Nat.add_sub_cancel]

theorem active_iff (u : Shows A M A.n) (w : Gate A) :
    linked (M w.m) w.a ↔ w.Active :=
  linked_iff ((u (gate_rise w).bound_col).change (gate_rise w).same (Nat.lt_succ_self _))

theorem shows_old (u : Shows A M A.n) (w : Gate A) : Shows w.X M (w.last+1) :=
  u.change w.start.symm w.size le_rfl

theorem shows_front (u : Shows A M A.n) (p : Plan w) : Shows p.F M w.x :=
  u.change p.prev (w.current.trans w.size).le le_rfl

theorem projected_col (u : Shows A M A.n) (p : Plan w) :
    Reads p.F w.x (project M w.a w.d w.x) :=
  project_ok p.slice (shows_front u p) (shows_old u w (Nat.lt_succ_self _))

structure Panel where
  s : Site
  y : Nat
  k : Addr
  b : Nat
  deriving Repr

def panel (M : Mat) (s : Site) : Panel :=
  let C := project M s.a s.d s.x
  ⟨s,peak C s.x,top C,child M s.tip s.a⟩

def view (p : Plan w) : Panel := ⟨here w,p.y,p.K,p.b⟩

theorem panel_eq (u : Shows A M A.n) (p : Plan w) : panel M (here w) = view p := by
  have b := projected_col u p
  have c := child_eq (u w.size) p.next (.inr p.hit)
  change Panel.mk _ (peak (project M w.a w.d w.x) w.x) (top (project M w.a w.d w.x)) (child M w.last w.a) = _
  rw [peak_eq b p.top,top_eq b p.top,c];rfl

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.panel_eq
