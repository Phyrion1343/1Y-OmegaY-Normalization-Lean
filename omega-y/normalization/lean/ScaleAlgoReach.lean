import ScaleAlgoProject

/-!
Computable paths, child selection, and last subtree reaching a specified threshold.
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
def linked (C : Col) (i : Nat) := ∃ z ∈ C, z.2 = i
instance (C : Col) (i : Nat) : Decidable (linked C i) := by unfold linked;infer_instance

theorem linked_iff (r : Reads A j C) : linked C i ↔ Touch A i j := by
  constructor
  · rintro ⟨⟨k,q⟩,t,y⟩
    obtain rfl : q = i := y
    exact touch (r.mp t)
  rintro ⟨k,v⟩
  exact ⟨_,r.mpr v,rfl⟩

def child (M : Mat) (x a : Nat) :=
  first (x+1) (fun i => a < i ∧ (i = x ∨ linked (M x) i))

theorem child_eq (r : Reads A x (M x)) (v : Child A a i) (u : Contains A i x) :
    child M x a = i := by
  apply first_eq (Nat.lt_succ_of_le u.le)
  · exact ⟨v.path.lt,u.imp_right (linked_iff r).mpr⟩
  intro j l e
  have b : Contains A j x := e.2.imp_right (linked_iff r).mp
  exact v.last e.1 ((b.earlier u l.le).to_touch l)

def reachesAt (M : Mat) (a : Nat) (K : Addr) (j : Nat) : Prop :=
  ∃ i < j+1, (i = j ∨ linked (M j) i) ∧ (∃ z ∈ M i, z.2 = a ∧ K < z.1)

instance (M : Mat) (a : Nat) (K : Addr) (j : Nat) : Decidable (reachesAt M a K j) := by
  unfold reachesAt;infer_instance

def reaches (M : Mat) (n t a : Nat) (K : Addr) : Prop :=
  ∃ j < n, t ≤ j ∧ reachesAt M a K j

instance (M : Mat) (n t a : Nat) (K : Addr) : Decidable (reaches M n t a K) := by
  unfold reaches;infer_instance

def endpoint (M : Mat) (n a : Nat) (K : Addr) :=
  last n (reachesAt M a K)

def alert (M : Mat) (n t a : Nat) (K : Addr) : Prop :=
  K.deg = 0 ∧ K.q < a ∧ ∃ j < n, t ≤ j ∧ reachesAt M K.q K j ∧ (K,a) ∈ M j

instance (M : Mat) (n t a : Nat) (K : Addr) : Decidable (alert M n t a K) := by
  unfold alert;infer_instance

theorem reachesAt_iff (u : Shows A M n) (l : j < n) : reachesAt M a K j ↔ TallAt A a K j := by
  constructor
  · rintro ⟨i,t,g,⟨k,r⟩,y,s,z⟩
    obtain rfl : r = a := s
    exact ⟨i,k,(u (by omega : i < n)).mp y,z,g.imp_right (linked_iff (u l)).mp⟩
  rintro ⟨i,k,b,g,c⟩
  exact ⟨i,Nat.lt_succ_of_le c.le,c.imp_right (linked_iff (u l)).mpr,
    (k,a),(u (c.le.trans_lt l)).mpr b,rfl,g⟩

theorem reaches_iff (u : Shows A M A.n) : reaches M A.n t a K ↔ Table.Tall A t a K := by
  constructor
  · rintro ⟨j,z,p,h⟩
    exact ⟨_,p,(reachesAt_iff u z).mp h⟩
  rintro ⟨j,p,h⟩
  exact ⟨_,h.bound,p,(reachesAt_iff u h.bound).mpr h⟩

theorem endpoint_eq (u : Shows A M A.n) (z : EndAt A a K t) :
    endpoint M A.n a K = t := by
  refine last_eq z.1.bound ((reachesAt_iff u z.1.bound).mpr z.1) ?_
  exact fun j l v h => z.2 ⟨j,l,(reachesAt_iff u v).mp h⟩

theorem alert_iff (u : Shows A M A.n) : alert M A.n t a K ↔ RootAlert A t a K := by
  constructor
  · rintro ⟨d,e,j,z,p,h,b⟩
    exact ⟨d,e,j,p,(reachesAt_iff u z).mp h,(u z).mp b⟩
  rintro ⟨d,e,j,p,h,b⟩
  exact ⟨d,e,j,h.bound,p,(reachesAt_iff u h.bound).mpr h,(u h.bound).mpr b⟩

end Machine

end OmegaY.Normalization.Scale
