import ScaleChildCases

/-!
The priority test leaves the projected comparison valid in the extra-child branch. Higher degrees need no zero-degree guard.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B S F X D Y T V W Z : Table} {a x m n i j y c r s t b : Nat}
  {K L J M : Addr} {u : Gate A} {p : Plan u}
open OneY.Normalization (push pull push_strict pull_push)

namespace Plan

def Space (p : Plan u) (c : Nat) :=
  c < p.K.q ∧ p.K.q ≤ u.a ∧ Risk A u.last p.K

theorem next_child (p : Plan u) (h : ¬p.More) (v : Touch A u.a (u.last+1)) :
    Child A u.a (u.last+1) := by
  refine ⟨v,?_⟩
  intro j l z
  have t := Nat.lt_trans p.base p.hit.lt
  have w := z.lt
  obtain ⟨_,b⟩ := z
  exact p.free h l (by omega) (by omega) b

theorem uses_next (p : Plan u) (h : ¬p.More)
    (v : Uses A (u.last+1) u.a M) : A M u.a (u.last+1) := by
  obtain ⟨j,w,b⟩ := v
  exact (p.next_child h (u.valid.interval (touch b)
    (Nat.lt_succ_of_lt (Nat.lt_trans p.base p.hit.lt)) w)).height u.valid w b

theorem no_high (p : Plan u) (h : ¬p.More) (z : ¬ A u.H u.a (u.last+1)) :
    ¬Tall A (u.last+1) u.a (u.H.lip u.a) := by
  intro v
  have w := v.at_start u.valid (Nat.lt_succ_of_lt (Nat.lt_trans p.base p.hit.lt))
  obtain ⟨b,M,c,e,m,s⟩ := w.direct u.valid
  rcases e with f|f
  · subst b;exact z (Table.lower m ((u.prior.loc u.root.left).mpr (loc u.root.bit)) ((Addr.lip_le _ _).trans s.le))
  exact (p.next_child h w.path).last c.path.lt f

theorem Space.earlier (z : p.Space c) : c < u.a :=
  Nat.lt_of_lt_of_le z.1 z.2.1

theorem Space.inherited (z : p.Space c) (h : p.Pick c L) :
    c = u.H.q ∧ L = u.H ∧ RootAlert A p.cutAt u.a u.H ∧
      (p.Extra → ¬Risk A p.cutAt p.K) := by
  have v := z.earlier
  cases h with
  | low => exact False.elim (Nat.lt_irrefl _ z.1)
  | direct => exact False.elim (Nat.lt_irrefl _ v)
  | inherited a b => exact ⟨rfl,rfl,b,a⟩

theorem Space.no_cut (z : p.Space c) (h : p.Pick c L) : ¬p.Cut := by
  intro w
  obtain ⟨_,_,⟨_,_,j,l,_,a⟩,no⟩ := z.inherited h
  apply no (.inl w)
  refine ⟨j,l,?_⟩
  rcases Nat.eq_or_lt_of_le z.2.1 with e|e
  · have u' := w.1.smaller
    rw [e]
    exact .here a u'
  exact ((z.2.2.earlier (Nat.le_of_lt (Nat.lt_trans p.base p.hit.lt))).at_start
    u.valid e).trans (.inr (touch a))

theorem Space.previous (z : p.Space c) (h : p.Pick c L) :
    Unrestricted p.F u.X u.a u.d := by
  apply p.slice.unrestricted p.ordered p.width (u.clash.root p.active)
  exact fun y d w => Classical.byContradiction fun k => z.no_cut h ⟨⟨y,d,w⟩,k⟩

theorem Space.remaining (z : p.Space c) (h : p.Pick c L)
    (no : ¬p.More) (w : ¬ A u.H u.a (u.last+1)) :
    p.Seam ∧ Unrestricted p.F p.old.down u.a u.d := by
  obtain ⟨_,_,⟨_,_,j,l,_,a⟩,skip'⟩ := z.inherited h
  have kept : p.Keep := by
    rcases p.cutting with ⟨v,_⟩|⟨_,v⟩
    · exact v
    rw [v] at l
    exact False.elim (w (p.uses_next no ⟨_,l,a⟩))
  have sg := (kept.resolve_left no).1
  refine ⟨sg,(p.lower sg).1.unrestricted p.ordered p.width
    ((u.clash.root p.active).change p.old.down_same u.axis) ?_⟩
  intro e d b
  by_contra m
  have low : p.Low := ⟨e,d,(p.old.down_same u.axis).mp b⟩
  have hit := Classical.byContradiction (fun r => z.no_cut h ⟨low,r⟩)
  exact False.elim (skip' (.inr ⟨⟨low,sg,hit,m⟩,kept,no,p.no_high no w⟩)
    (z.2.2.earlier (by rw [show p.cutAt = p.b from if_pos kept];exact Nat.le_of_lt p.hit.lt)))

end Plan
theorem Plan.Space.change (z : p.Space c) (h : p.Pick c L) (l : p.cutAt ≤ j)
    (e : Division A B c L j) :
    ∃ F W, Extended u p.F F ∧ Paste B F W (c+1) ∧ Change A W u.x := by
  have ca := z.earlier
  have w := h.within l e
  obtain ⟨F,g,o⟩ := p.extend
  have prev := z.previous h
  obtain ⟨T,t⟩ := Extended.old (u:=u)
  refine ⟨F,?_⟩
  suffices ∃ W, Paste B F W (c+1) ∧ Change A W u.x by
    obtain ⟨W,b,r⟩ := this
    exact ⟨_,g,b,r⟩
  by_cases v : p.More
  · exact p.spaced e ca w g o t prev (Same.refl _ _) (p.continued e ca w v t)
  by_cases q : A u.H u.a (u.last+1)
  · exact p.spaced e ca w g o t prev (Same.refl _ _) (p.new_child e ca w q t)
  obtain ⟨sg,cov⟩ := z.remaining h v q
  obtain ⟨Y,y⟩ := Extended.lower p
  exact p.spaced e ca w g o y cov (p.old.down_same.symm.restrict u.axis)
    (p.decreased e ca w sg y)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.Space.change
