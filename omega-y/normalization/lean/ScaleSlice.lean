import ScaleCrown

/-!
The inverse projection exists by descending one finite last column from a strict majorant. No ordinal search enters the construction.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
def Filled (X : Table) (a d : Nat) :=
  ∀ ⦃g i⦄, a ≤ i → X g i (a+d) → X.Covered (push a d) a (a+d) g

structure Slice (p : Peak A x K y) (X D Y : Table) (a d : Nat) : Prop where
  left : A.n = x+1
  width : X.n = x+d+1
  cut : a < x
  pos : 0 < d
  pre : Same X A (a+1)
  floor : Slide p.down D a d (x+1)
  ceil : Slide A Y a d (x+1)
  start : Same D X (x+d)
  end' : Same X Y (x+d)
  above : Short D (x+d) X (x+d) (x+d)
  below : AtMost X Y (x+d)
  ordered : Ordered X
  filled : Filled X a d

theorem project_exists (h : Slide X X a d x) (l : a < x) (dp : 0 < d)
    (o : X.Ordered) (w : X.n = x+d+1) (g : Filled X a d) (v : Moved X X D a d x)
    (u : Short D (x+d) X (x+d) (x+d)) :
    ∃ F K y, ∃ p : Peak F x K y, ∃ L U,
      F.Ordered ∧ Same F X x ∧ Short X x F x x ∧
      Slice p X L U a d ∧ L.n = x+d+1 ∧ U.n = x+d+1 := by
  obtain ⟨A,Y,r,aw,b,y,q⟩ := moved_above h l o
  have above : Short X x A x x :=
    (Slide.reflect_lt v.slide y.slide l (v.pre.trans y.pre.symm) (u.trans q)).2
  have upper := q.1
  clear q
  revert Y r aw b y above upper
  apply A.last_induction x
  · intro C z _ _ _ _ _ t
    obtain ⟨_,_,_,e,_⟩ := t.witness
    exact (z e).elim
  intro F k i p ih Y r fw s y high cap
  have t := p.down_same.trans s
  obtain ⟨L,b⟩ := move_last (h.source t) l
  rcases b.pre.total with lower|lower
  · by_cases match' : Match L (x+d) X (x+d) (x+d)
    · have q := Slide.reflect_lt v.slide b.slide l (v.pre.trans b.pre.symm)
        (u.trans_dom match'.symm.dom)
      exact ih L (r.down p) p.down_n t b q.2 match'.symm.dom
    exact ⟨F,k,i,p,L,Y,r,s,high,⟨fw,w,l,dp,s.symm.restrict l,b.slide,y.slide,
      b.pre,y.pre.symm,⟨lower,match'⟩,cap,o,g⟩,b.width,y.width⟩
  have q := Slide.reflect_lt v.slide b.slide l (v.pre.trans b.pre.symm) (u.trans_dom lower)
  exact ih L (r.down p) p.down_n t b q.2 lower

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.project_exists
