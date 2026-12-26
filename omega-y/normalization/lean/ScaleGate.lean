import ScaleSeparate

/-!
Local data at a failing comparison. A shortest such comparison exists on every nonstandard input.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B S W T : Table} {a m t : ℕ}

/-- A failed comparison with the repeated block of a reachable controller. -/
structure Gate (A : Table) where
  G : Table
  X : Table
  Z : Table
  H : Addr
  a : Nat
  m : Nat
  n : Nat
  x : Nat
  root : Peak G m H a
  clash : Mismatch root X Z x n
  source : A.take (x+(n+1)*(m-a)+1) = X
  valid : Ordered A
  generator : Ordered G
  reachable : Local X G x

namespace Gate
variable (g : Gate A)

abbrev d := (g.n+1)*(g.m-g.a)
abbrev last := g.x+g.d
abbrev anchor := g.a+g.d

theorem offset : 0 < g.d := g.clash.offset
theorem cut : g.a < g.x := g.clash.first
theorem stop : g.x ≤ g.m := g.clash.last
theorem axis : g.anchor < g.last := Nat.add_lt_add_right g.cut _
theorem border : g.m ≤ g.anchor := by unfold anchor d;rw [g.clash.border_eq];exact border_ge _ _ _
theorem size : g.last < A.n := by
  have w := g.clash.width
  rw [← g.source,take_n] at w
  exact Nat.le_of_eq (show g.last+1 = g.last+1 from rfl) |>.trans
    (by unfold last d;omega)
theorem start : Same A g.X (g.last+1) := by rw [← g.source];exact (take_same _ _).symm
theorem prior : Same A g.G g.m :=
  (g.start.restrict (Nat.le_trans g.border (Nat.le_trans (Nat.le_of_lt g.axis) (Nat.le_succ _)))).trans g.clash.same

def Active := Touch g.root.down g.a g.m

theorem independent (z : ¬g.Active) :
    ∃ S, Ins S A g.a g.d ∧ Change A S g.x :=
  g.clash.independent_change z g.valid g.source g.generator g.reachable

end Gate

/-- The projected prefix and the distinguished direct child are kept
separate from the choice of a suffix cut. -/
structure Plan (g : Gate A) where
  F : Table
  D : Table
  Y : Table
  K : Addr
  y : Nat
  k : Addr
  z : Nat
  b : Nat
  top : Peak F g.x K y
  old : Peak g.X g.last k z
  slice : Slice top g.X D Y g.a g.d
  width : D.n = g.last+1
  ordered : Ordered F
  same : Same F g.X g.x
  higher : Short g.X g.x F g.x g.x
  active : g.Active
  child : Child g.X g.a b
  through : Contains g.X b g.anchor
  path : Touch g.X b g.last
  early : b ≤ g.m

theorem Gate.prepare (g : Gate A) (h : g.Active) : Nonempty (Plan g) := by
  obtain ⟨F,K,y,p,D,Y,o,s,u,t,w,_⟩ := g.clash.projection
  obtain ⟨b,c,v,j,e⟩ := g.clash.branch h
  rcases split_last g.X g.last with z|⟨k,i,l⟩
  · obtain ⟨_,z'⟩ := j;exact False.elim (z z')
  exact ⟨⟨F,D,Y,K,y,k,i,b,p,l,t,w,o,s,u,h,c,v,j,e⟩⟩

theorem Shortest.gate (h : Shortest A a m t) (o : Ordered A) :
    ∃ u : Gate A, u.a = a ∧ u.m = m ∧ u.last = t := by
  obtain ⟨G,K,p⟩ := h.controller o
  obtain ⟨x,n,l,v,e⟩ := offset_exists h.bad.left h.bad.start
  subst t
  obtain ⟨Z,z⟩ := p.mismatch o h.bad l v
  have w := h.bad.start
  have b := h.bad.bound_end
  obtain ⟨F,i,r,u⟩ := o.rise (by omega : 0 < x) (by omega)
  have same : (A.take (x+(n+1)*(m-a)+1)).take (x+1) = A.take (x+1) := take_take _ (by omega)
  exact ⟨⟨G,_,Z,K,a,m,n,x,p.peak,z,rfl,o,p.ordered,F,i,r,⟨u.peak,u.width,u.ordered,u.start.trans same.symm⟩,h.reach p l v u⟩,rfl,rfl,rfl⟩

theorem Gate.excess (v : Gate A) : Excess A v.a v.m v.last := by
  let j := v.last-(v.m-v.a)
  have l := v.root.left
  have t := Nat.lt_of_le_of_lt v.border v.axis
  have eq : j+(v.m-v.a) = v.last := by unfold j;omega
  have p := v.clash.tiles.period l (Nat.succ_pos 0) (Nat.le_refl (v.n+1))
  rw [Nat.one_mul] at p
  have w : j ≤ Table.border v.m v.a v.n := by
    have := v.stop
    unfold j Gate.last Gate.d Table.border
    rw [Nat.succ_mul];omega
  have s : Same v.Z A v.last := v.clash.prior.trans
    (v.start.symm.restrict (Nat.le_succ _))
  refine ⟨v.m-v.a,j,by omega,eq,Nat.sub_pos_of_lt l,by omega,
    v.Z,(p.restrict (Nat.succ_le_succ w)).source (s.symm.restrict (by omega)),?_,?_⟩
  · rwa [eq]
  · rw [eq]
    exact Short.change_right v.clash.lost v.start

theorem has_gate (o : Ordered A) (h : ¬ Regular A) :
    ∃ g : Gate A, Shortest A g.a g.m g.last := by
  obtain ⟨a,m,t,s⟩ := not_regular h
  obtain ⟨g,rfl,rfl,rfl⟩ := s.gate o
  exact ⟨g,s⟩

theorem Gate.not_regular (g : Gate A) : ¬ Regular A := fun s => s g.excess.period

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Gate.prepare
#print axioms OmegaY.Normalization.Scale.Table.has_gate
