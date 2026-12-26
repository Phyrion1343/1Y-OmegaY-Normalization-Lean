import AlgoRestore
import SeamRows

/-! # Executable gate data and recovery of the projected prefix -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}

/-- Indices used by the local rewrite, all zero-based. -/
structure Site where
  a : Nat
  d : Nat
  x : Nat
  h : Label

def site (M : Mat) (m t : Nat) : Site :=
  let a := anchor M m
  let d := offset a m t
  ⟨a,d,t-d,raisedCol M m a⟩

def here (w : Gate A) : Site := ⟨w.a,w.d,w.x,key w.H w.g⟩

theorem gate_rise (w : Gate A) : Rise A w.G w.m w.H w.g w.a := by
  have g := w.controlling
  have s : Same A w.root.down (w.m+1) :=
    (w.start.restrict (Nat.succ_le_succ g.le)).trans w.clash.front
  refine ⟨w.root,w.clash.origin,w.generator,?_⟩
  exact (take_eq s (Nat.le_trans (Nat.succ_le_succ g.le) w.size) w.root.down_n).symm

theorem site_eq (u : Shows A M A.n) (w : Gate A) :
    site M w.m w.last = here w := by
  obtain ⟨c,h⟩ := controller u (gate_rise w).bound_col (gate_rise w)
  have r := (c w.root.left).edge w.root.edge
  have z : offset w.a w.m w.last = w.d := offset_eq w.cut w.stop (w.n+1)
  simp only [site,here,h,z,r]
  exact congrArg (fun x => Site.mk w.a w.d x (key w.H w.g)) (Nat.add_sub_cancel _ _)

theorem inactive (u : Shows A M A.n) (w : Gate A) :
    nextKey M w.a ⊥ = key w.H w.g ↔ ¬ w.Active := by
  have h := gate_rise w
  have a := h.bound_col
  have c := (u a).change h.same (Nat.lt_succ_self _)
  rw [u.first_row (Nat.lt_trans w.root.left a) w.row,←lower_at (u.change h.pre a.le) w.root c]
  exact (c w.root.left).none

theorem shows_old (u : Shows A M A.n) (w : Gate A) : Shows w.X M (w.last+1) :=
  u.change w.start.symm w.size

theorem shows_front (u : Shows A M A.n) (p : Plan w) : Shows p.F M w.x :=
  (shows_old u w).change p.same (Nat.le_trans w.current.le (Nat.le_succ _))

theorem projected_col (u : Shows A M A.n) (p : Plan w) :
    Column p.F w.x (project M w.a w.d w.x) :=
  projected (shows_old u w) (shows_front u p) p.slice

theorem projected_seam (u : Shows A M A.n) (p : Plan w) :
    seam M w.a w.d w.x (project M w.a w.d w.x) ↔ p.Seam :=
  seam_iff (shows_old u w) (shows_front u p) p.slice p.old p.width (projected_col u p)

theorem projected_child (u : Shows A M A.n) (p : Plan w) :
    child M w.last w.a = p.b :=
  (shows_old u w).child_eq (Nat.lt_succ_self _) p.child (.inr p.path)

end OneY.Normalization.Machine
