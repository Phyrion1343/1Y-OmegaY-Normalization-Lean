import ScaleRetain

/-!
The choice of the untouched suffix, including the two exceptional row tests. This file covers retention and exact pruning when no split is needed.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B T : Table}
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
theorem free (h : ¬ Touch A p.b (g.last+1)) : Free A (g.a+1) (g.last-g.a) :=
  ended_branch g.valid p.next (.inr p.hit) p.base (Nat.le_of_lt p.hit.lt) h

def More := Touch A p.b (g.last+1)
def Seam := p.old.down ≠ p.D
def Low := p.y = g.a ∧ p.K.deg = 0 ∧ g.X p.K g.a g.anchor
def Cut := p.Low ∧ ¬ g.X p.K g.anchor g.last
def Cap := p.Low ∧ p.Seam ∧ g.X p.K g.anchor g.last ∧
  ¬ p.old.down p.K g.anchor g.last
def Keep := p.More ∨ (p.Seam ∧ ¬ (p.Cap ∧ Risk A (g.last+1) p.K))

theorem more (h : p.More) : Available A g.X p.b g.last :=
  Available.more g.valid g.source p.path h

theorem lower (h : p.Seam) :
    Slice p.top p.old.down p.D p.Y g.a g.d ∧ Available A p.old.down p.b g.last := by
  have t := (p.slice.step_or_equal p.old p.ordered p.width).resolve_left h
  exact ⟨t,Available.less g.source g.clash.width g.clash.ordered p.old
    (t.retain_path p.same p.higher g.clash.ordered (g.clash.old p.active) p.path
      p.through.le p.old.down_same)⟩

def Extra := p.Cut ∨
  (p.Cap ∧ p.Keep ∧ ¬p.More ∧ ¬Tall A (g.last+1) g.a (g.H.lip g.a))

def Plain (t : Nat) := ¬Tall A t g.a (g.H.lip g.a) ∧ ¬RootAlert A t g.a g.H ∧
    (p.Extra → ¬Risk A t p.K)

theorem secure {t : Nat} (plain : p.Plain t) (l : g.a < t) :
    Secured A g.X t g.a g.d :=
  g.clash.secured (g.start.restrict (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_lt g.cut)
    (Nat.le_add_right _ _)))) g.valid l plain.1 plain.2.1

theorem retained (h : p.Keep) (plain : p.Plain p.b) :
    ∃ S W, Ins S A (g.a+1) (p.b-(g.a+1)) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x := by
  have z := p.secure plain p.base
  by_cases v : p.More
  · refine retain_change p.slice p.width (g.clash.root p.active) g.valid (p.more v) p.next p.ordered p.prev p.advance z ?_
      p.early g.clash.origin g.prior p.reach
    exact fun y d l m => plain.2.2 (.inl ⟨⟨y,d,l⟩,m⟩)
  obtain ⟨j,_⟩ := h.resolve_left v
  obtain ⟨u,w⟩ := p.lower j
  refine retain_change u p.width ((g.clash.root p.active).change p.old.down_same g.axis) g.valid w p.next p.ordered p.prev p.advance
    (z.same (p.old.down_same.restrict g.axis)) ?_ p.early g.clash.origin g.prior p.reach
  intro y d l m
  have l' : g.X p.K g.a g.anchor := (p.old.down_same g.axis).mp l
  apply plain.2.2
  by_cases e : g.X p.K g.anchor g.last
  · exact .inr ⟨⟨⟨y,d,l'⟩,j,e,m⟩,h,v,fun risk =>
      plain.1 (by obtain ⟨b,a',r⟩ := risk;exact ⟨b,Nat.le_trans
        (Nat.le_trans (Nat.le_of_lt p.path.lt) (Nat.le_succ _)) a',r⟩)⟩
  exact .inl ⟨⟨y,d,l'⟩,e⟩

noncomputable def cutAt := @ite Nat p.Keep (Classical.propDecidable _) p.b (g.last+1)

theorem first : g.a < p.cutAt := by
  unfold cutAt;split
  · exact p.base
  have := g.cut
  unfold Gate.last;omega

theorem discarded_exact (h : ¬p.More) (plain : p.Plain (g.last+1)) (eq : p.old.down = p.D) :
    ∃ S W, Ins S A (g.a+1) (g.last-g.a) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x := by
  refine erase_using p.slice g.valid g.source p.ordered p.same p.higher
    (p.secure plain (by have := g.cut;omega)) (p.free h) ?_
  intro P e f s v o t
  exact Scene.erased_exact p.old p.slice p.powered (g.clash.root p.active) eq
    (by rw [e];exact fun y d l m => plain.2.2 (.inl ⟨⟨y,d,l⟩,m⟩)) f s v o t

theorem without_split (h : p.Plain p.cutAt) :
    (∃ S W, Ins S A (g.a+1) (p.cutAt-(g.a+1)) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x)
      ∨ (¬p.Keep ∧ p.Cap ∧ Risk A (g.last+1) p.K) := by
  by_cases l : p.Keep
  · left
    have z : p.cutAt = p.b := if_pos l
    rw [z] at h ⊢
    exact p.retained l h
  by_cases e : p.Seam
  · exact .inr ⟨l,Classical.byContradiction fun k => l (.inr ⟨e,k⟩)⟩
  left
  have z : p.cutAt = g.last+1 := if_neg l
  rw [z] at h ⊢
  rw [Nat.add_sub_add_right]
  exact p.discarded_exact (fun u => l (.inl u)) h (Classical.byContradiction e)

end Plan

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.retained
#print axioms OmegaY.Normalization.Scale.Table.Plan.discarded_exact
#print axioms OmegaY.Normalization.Scale.Table.Plan.without_split
