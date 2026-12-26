import Separate

/-! # Local data at a failed comparison -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S W T : Table}

/-- A failed comparison with the repeated block of a reachable controller. -/
structure Gate (A : Table) where
  G : Table
  X : Table
  Z : Table
  H : Nat
  g : Nat
  a : Nat
  m : Nat
  n : Nat
  x : Nat
  root : Peak G m H g a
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
  K : Nat
  r : Nat
  y : Nat
  k : Nat
  q : Nat
  z : Nat
  b : Nat
  top : Peak F g.x K r y
  old : Peak g.X g.last k q z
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
  obtain ⟨F,K,r,y,p,D,Y,o,s,u,t,w,_⟩ := g.clash.projection
  obtain ⟨b,c,v,j,e⟩ := g.clash.branch h
  rcases split_last g.X g.last with z|⟨k,q,i,l⟩
  · obtain ⟨_,_,z'⟩ := j;exact False.elim (z z')
  exact ⟨⟨F,D,Y,K,r,y,k,q,i,b,p,l,t,w,o,s,u,h,c,v,j,e⟩⟩

namespace Plan
variable {g : Gate A} (p : Plan g)

theorem base : g.a < p.b := p.child.path.lt
theorem next : Child A g.a p.b := p.child.change g.start
  (Nat.lt_succ_of_lt (p.path.lt))
theorem hit : Touch A p.b g.last := p.path.change g.start (Nat.lt_succ_self _)
theorem prev : Same p.F A g.x := p.same.trans
  (g.start.symm.restrict (by unfold Gate.last;omega))
theorem advance : Short A g.x p.F g.x g.x :=
  (g.start.symm.restrict (by unfold Gate.last;omega : g.x+1 ≤ g.last+1)).short p.higher
theorem reach : Comes g.G p.F :=
  g.reachable.reach p.same p.higher p.ordered p.slice.left
theorem powered : Powered p.F g.X g.a g.d :=
  g.clash.powered p.active g.reachable p.slice p.same p.higher p.ordered
theorem free (h : ¬ Touch A p.b (g.last+1)) : Free A (g.a+1) (g.last-g.a) :=
  ended_branch g.valid p.next (.inr p.hit) p.base (Nat.le_of_lt p.hit.lt) h

def More := Touch A p.b (g.last+1)
def Seam := p.old.down ≠ p.D
def Low := p.y = g.a ∧ g.X p.K p.r g.a g.anchor
def Cut := p.Low ∧ ¬ g.X p.K p.r g.anchor g.last
def Cap := p.Low ∧ p.Seam ∧ g.X p.K p.r g.anchor g.last ∧
  ¬ p.old.down p.K p.r g.anchor g.last
def Keep := p.More ∨ (p.Seam ∧ ¬ (p.Cap ∧ Risk A (g.last+1) p.r p.K))

theorem more (h : p.More) : Available A g.X p.b g.last :=
  Available.more g.valid g.source p.path h

theorem lower (h : p.Seam) :
    Slice p.top p.old.down p.D p.Y g.a g.d ∧ Available A p.old.down p.b g.last := by
  have t := (p.slice.step_or_equal p.old p.ordered p.width).resolve_left h
  exact ⟨t,Available.less g.source g.clash.width g.clash.ordered p.old
    (t.retain_path p.same p.higher g.clash.ordered (g.clash.old p.active) p.path
      p.through.le p.old.down_same)⟩

end Plan

end OneY.Normalization.Table
