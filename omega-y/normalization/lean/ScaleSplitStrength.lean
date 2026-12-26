import ScaleOldGap

/-!
Self-root split candidates at a marked column must clear the old strength.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {w : Gate A} {p' : Plan w}

/-- The old endpoint at the anchor cannot be stuck in the gap. -/
theorem Plan.Low.rises (z : p'.Low) (h : Mark A d p'.K.q J)
    (e : p'.K ≤ renew d p'.K.q J) :
    (∃ P : Addr, A (P.tip d 0) d p'.K.q ∧ p'.K = P.tip p'.K.q 0) ∧
      w.X p'.K w.anchor w.last := by
  have l := le z.link
  obtain ⟨P,b,t,s,eq⟩ := h.test (Loc_self (loc z.link)) rfl z.2.1 e
  have y := h.parent.path.lt
  have g := l.trans w.start_anchor.le
  have q := touch (root z.left_bit)
  have f : A (P.tip d 0) w.anchor w.last :=
    z.lower (Loc_pred b (loc z.link) rfl t) (y.trans_le l) t
  have v : A (P.tip p'.K.q 0) w.anchor w.last := by
    by_contra n
    have r := h.stuck w.valid g f q n
    have u : TallAt A w.anchor (P.tip d 0) w.last := by
      obtain ⟨c,p,u⟩ := (w.final p'.active).child
      have a := p'.from_anchor p u.le z.link
      exact ⟨_,_,a,t.trans_le (map_before (valid z.link) l (pos z.link)),u⟩
    obtain ⟨_,x⟩ := (h.old b g q r le_rfl (Addr.tip_left _ y _ _)).2.2 u
    obtain ⟨_,m⟩ := x
    exact t.not_ge (m.high z.left_bit).1
  have eq' := eq.resolve_right fun c => (c l).not_ge (z.high v)
  exact ⟨⟨P,b,eq'⟩,(w.start (Nat.lt_succ_self _)).mp (Table.lower v (dest z.link) s)⟩

theorem Passed.block (h : Passed A i K t) (e : Excess A a m x) (l : i ≤ a)
    (u : x ≤ t) (v : a = i → A K i m) : False := by
  obtain ⟨d,j,rfl,rfl,z⟩ := e
  exact h l u v z

theorem Mark.contradiction_at (h : Mark A d i J) (w : Gate A) (l : i ≤ w.a)
    (u : w.last ≤ t) (b : A (P.tip d 0) d i) (z : EndAt A i (P.tip i 0) t)
    (e : w.a = i → A (P.tip i 0) i w.anchor) (y : Top A t (P.tip i 0)) : False :=
  (h.shield b z y).block w.excess l u
    (fun g => (w.back (Nat.le_of_eq g.symm)).mp (e g))

theorem Plan.Cap.last (v : p'.Cap) : Peak A w.last p'.K w.anchor := by
  obtain ⟨a,b⟩ := p'.old.lost v.2.2.1 v.2.2.2
  rw [a,b]
  exact p'.old.change w.start (Nat.lt_succ_self _)

theorem Plan.Extra.above (z : p'.Extra) (v : Risk A p'.cutAt p'.K)
    (h : Mark A d p'.K.q J) : renew d p'.K.q J < p'.K := by
  by_contra! e
  obtain ⟨⟨P,b,u⟩,r⟩ := (Plan.Extra.low _ z).rises h e
  rcases z with z | ⟨c,g,m,_⟩
  · exact z.2 r
  have w' : ¬Risk A (w.last+1) p'.K :=
    fun t => (g.resolve_left m).2 ⟨c,t⟩
  have t : EndAt A p'.K.q p'.K w.last := by
    refine ⟨?_,w'⟩
    have l : p'.cutAt = p'.b := if_pos g
    have a := v.at_start w.valid ((Table.le c.1.link).trans_lt p'.first)
    rw [l] at a
    exact a.trans (.inr p'.hit)
  apply h.contradiction_at w (Table.le c.1.link) le_rfl b
  · rwa [← u]
  · intro y
    have t' := c.1.link
    rwa [← u,← y]
  · rw [← u]
    exact ⟨_,c.last⟩

theorem Plan.inherited_above (p : Plan w) (t : RootAlert A p.cutAt w.a w.H)
    (h : Mark A d w.H.q J) : renew d w.H.q J < w.H := by
  by_contra! r
  obtain ⟨P,b,e,s,_⟩ := h.test (Loc_self w.row) rfl t.1 r
  have g := t.2.1
  have v := (touch (w.row.source g)).trans (w.pressing p.active)
  have y := w.predecessor (Loc_pred b w.row rfl e) e
  have z := h.stuck w.valid g.le y v (fun c => w.not_here (Table.lower c w.row s))
  obtain ⟨_,_,j,l,_,f⟩ := t
  have k := p.next.height w.valid (p.b_le.trans l) f
  have u : TallAt A w.a (P.tip d 0) w.anchor := ⟨_,_,k,e,p.throughA⟩
  exact ((h.old b g.le v z le_rfl (Addr.tip_left _ h.parent.path.lt _ _)).2.2
    u).1 ((w.final p.active).live w.valid)

theorem Plan.Pick.higher (k' : p'.Pick c L) (h : Mark A d c J) :
    renew d c J < L := by
  cases k' with
  | low z v => exact z.above v h
  | inherited _ t => exact p'.inherited_above t h
  | direct => exact (h.below p'.active).trans_le (Addr.lip_le _ _)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.Pick.higher
