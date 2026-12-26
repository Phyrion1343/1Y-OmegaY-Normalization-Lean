import Gate

/-! # The choice between deletion and retention without a split -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B T : Table}

namespace Plan
variable {g : Gate A} (p : Plan g)

def Extra := p.Cut ∨
  (p.Cap ∧ p.Keep ∧ ¬p.More ∧ ¬Tall A (g.last+1) g.a g.H g.g)

def Plain (t : Nat) := ¬Tall A t g.a g.H g.g ∧ ¬RootAlert A t g.a g.H g.g ∧
    (p.Extra → ¬Risk A t p.r p.K)

theorem secure {t : Nat} (plain : p.Plain t) (l : g.a < t) :
    Secured A g.X t g.a g.d :=
  g.clash.secured (g.start.restrict (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_lt g.cut)
    (Nat.le_add_right _ _)))) g.valid l plain.1 plain.2.1

theorem discarded (h : ¬p.Keep) (plain : p.Plain (g.last+1)) :
    ∃ S W, Ins S A (g.a+1) (g.last-g.a) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x := by
  refine erase_change p.slice p.powered p.old ?_ g.valid g.source p.ordered p.same p.higher
    (p.secure plain (by have := g.cut;omega)) (p.free (fun u => h (.inl u)))
  by_cases j : p.Seam
  · have cap : p.Cap ∧ Risk A (g.last+1) p.r p.K :=
      Classical.byContradiction fun e => h (.inr ⟨j,e⟩)
    exact .inr ⟨cap.1.1.1,cap.1.1.2,cap.1.2.2.1,cap.1.2.2.2,cap.2⟩
  exact .inl ⟨Classical.byContradiction j,fun y l m => plain.2.2 (.inl ⟨⟨y,l⟩,m⟩)⟩

theorem retained (h : p.Keep) (plain : p.Plain p.b) :
    ∃ S W, Ins S A (g.a+1) (p.b-(g.a+1)) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x := by
  have z := p.secure plain p.base
  by_cases v : p.More
  · refine retain_change p.slice g.valid (p.more v) p.next p.ordered p.prev p.advance z ?_
      p.early g.clash.origin g.prior p.reach
    exact fun y l m => plain.2.2 (.inl ⟨⟨y,l⟩,m⟩)
  obtain ⟨j,_⟩ := h.resolve_left v
  obtain ⟨u,w⟩ := p.lower j
  refine retain_change u g.valid w p.next p.ordered p.prev p.advance
    (z.same (p.old.down_same.restrict g.axis)) ?_ p.early g.clash.origin g.prior p.reach
  intro y l m
  have l' : g.X p.K p.r g.a g.anchor := (p.old.down_same g.axis).mp l
  apply plain.2.2
  by_cases e : g.X p.K p.r g.anchor g.last
  · exact .inr ⟨⟨⟨y,l'⟩,j,e,m⟩,h,v,fun risk =>
      plain.1 (by obtain ⟨b,a',r⟩ := risk;exact ⟨b,Nat.le_trans
        (Nat.le_trans (Nat.le_of_lt p.path.lt) (Nat.le_succ _)) a',r⟩)⟩
  exact .inl ⟨⟨y,l'⟩,e⟩

noncomputable def cutAt := @ite Nat p.Keep (Classical.propDecidable _) p.b (g.last+1)

theorem first : g.a < p.cutAt := by
  unfold cutAt;split
  · exact p.base
  have := g.cut
  unfold Gate.last;omega

theorem plain_change (h : p.Plain p.cutAt) :
    ∃ S W, Ins S A (g.a+1) (p.cutAt-(g.a+1)) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x := by
  by_cases l : p.Keep
  · have z : p.cutAt = p.b := if_pos l
    rw [z] at h ⊢
    exact p.retained l h
  have z : p.cutAt = g.last+1 := if_neg l
  rw [z] at h ⊢
  rw [Nat.add_sub_add_right]
  exact p.discarded l h

end Plan

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Plan.plain_change
