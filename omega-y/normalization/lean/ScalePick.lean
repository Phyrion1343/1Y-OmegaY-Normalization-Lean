import ScaleSplitUse

/-!
Priority of the three split tests. At a positive self degree the direct threshold uses the lip, not the original address.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A B S F X D Y T V W : Table} {a x m n i j y c r s : Nat}
  {K L J M : Addr} {u : Gate A}

theorem Division.no_high (e : Division A B c J x) : ¬Tall B (c+1) c J := by
  rintro ⟨_,_,_,k,b,w,_⟩
  exact w.not_ge (e.bound_at b)

theorem EndAt.skip (e : EndAt A c J x) (o : Ordered A)
    (l : c < a) (w : a ≤ x) : ¬Touch A a (x+1) :=
  fun t => e.2 ⟨_,Nat.le_refl _,(e.1.earlier o l w).trans (.inr t)⟩

namespace Plan

/-- The order in which a previous test can be overridden is
equivalent to checking the three alternatives in this order. -/
inductive Pick (p : Plan u) : Nat → Addr → Prop
  | low (cause : p.Extra) (risk : Risk A p.cutAt p.K) : Pick p p.K.q p.K
  | inherited (skip : p.Extra → ¬Risk A p.cutAt p.K)
      (alert : RootAlert A p.cutAt u.a u.H) : Pick p u.H.q u.H
  | direct (skip : p.Extra → ¬Risk A p.cutAt p.K)
      (quiet : ¬RootAlert A p.cutAt u.a u.H)
      (high : Tall A p.cutAt u.a (u.H.lip u.a)) : Pick p u.a (u.H.lip u.a)

variable (p : Plan u)

theorem pick : p.Plain p.cutAt ∨ ∃ c L, p.Pick c L := by
  by_cases e : p.Extra → ¬Risk A p.cutAt p.K
  · by_cases h : RootAlert A p.cutAt u.a u.H
    · exact .inr ⟨_,_,.inherited e h⟩
    by_cases t : Tall A p.cutAt u.a (u.H.lip u.a)
    · exact .inr ⟨_,_,.direct e h t⟩
    exact .inl ⟨t,h,e⟩
  have a : p.Extra := Classical.byContradiction fun v => e fun z => False.elim (v z)
  exact .inr ⟨_,_,.low a (Classical.byContradiction fun v => e fun _ => v)⟩

theorem Extra.low (h : p.Extra) : p.Low :=
  h.elim (fun v => v.1) (fun v => v.1.1)

theorem Extra.left (h : p.Extra) : p.K.q ≤ u.a :=
  Nat.le_trans p.top.root_le (Nat.le_of_eq (Extra.low p h).1)

theorem cutting : (p.Keep ∧ p.cutAt = p.b) ∨ (¬p.Keep ∧ p.cutAt = u.last+1) := by
  by_cases h : p.Keep
  · exact .inl ⟨h,if_pos h⟩
  exact .inr ⟨h,if_neg h⟩

theorem tall_used (t : Tall A p.cutAt u.a (u.H.lip u.a)) :
    Uses A p.cutAt u.a u.H := by
  obtain ⟨b,k,c,z,w,hi⟩ := (t.at_start u.valid p.first).direct u.valid
  have e : b = p.cutAt := by
    rcases z with e|e
    · exact e
    rcases p.cutting with ⟨_,g⟩|⟨l,g⟩
    · rw [g] at e;exact False.elim (p.next.last c.path.lt e)
    rw [g] at e
    have h' : Contains A b u.last := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e.lt) with r|r
      · exact .inl r
      exact .inr (u.valid.interval e r (Nat.le_succ _))
    have b' := c.unique p.next h' (.inr p.hit)
    exact False.elim (l (.inl (by unfold More;rw [← b'];exact e)))
  exact ⟨b,Nat.le_of_eq e.symm,Table.lower w ((u.prior.loc u.root.left).mpr (loc u.root.bit))
    ((Addr.lip_le _ _).trans hi.le)⟩

theorem Low.smaller {p : Plan u} (h : p.Low) : p.K < u.H :=
  u.root.edge_iff.mp ((u.clash.seam le_rfl).mp h.2.2) |>.2

theorem Gate_start (v : Gate A) : Same v.X v.G (v.a+1) :=
  v.clash.same.restrict v.root.left

namespace Pick
variable {p}

theorem left (h : p.Pick c L) : c ≤ u.a := by
  cases h with
  | low v _ => exact Extra.left p v
  | inherited _ v => exact v.2.1.le
  | direct => exact le_rfl

theorem found (h : p.Pick c L) : Tall A p.cutAt c L := by
  cases h with
  | low _ v => exact v
  | inherited _ v => exact ((alert_iff u.valid p.first).mp v).2.2.1
  | direct _ _ v => exact v

theorem location (h : p.Pick c L) : Loc A c L := by
  cases h with
  | low v _ =>
    have j := (Extra.left p v).trans_lt u.cut
    exact (p.prev.loc j).mp (loc (root p.top.bit))
  | inherited _ v => exact (u.prior.loc (v.2.1.trans u.root.left)).mpr (loc (root u.root.bit))
  | direct _ _ t =>
    obtain ⟨_,_,_,g,z,l,_⟩ := t
    exact ((u.prior.loc u.root.left).mpr (loc u.root.bit)).lip (fun e =>
      (Addr.le_sky g).not_gt (by rwa [e] at l))

theorem build (h : p.Pick c L) :
    ∃ j B, p.cutAt ≤ j ∧ Division A B c L j := by
  obtain ⟨j,l,e⟩ := h.found.last
  obtain ⟨B,d⟩ := Division.build u.valid e h.location
  exact ⟨j,B,l,d⟩

end Pick
end Plan

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.Pick.build
