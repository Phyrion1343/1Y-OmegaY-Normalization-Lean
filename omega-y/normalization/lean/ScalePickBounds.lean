import ScalePick

/-!
The selected test gives the required support and protection at the cut for every split.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A B S F X D Y T V W : Table} {a x m n i j y c r s : Nat}
  {K L J M : Addr} {u : Gate A}

namespace Plan
namespace Pick
variable {p : Plan u}
theorem within (h : p.Pick c L) (l : p.cutAt ≤ j) (e : Division A B c L j) :
    u.last ≤ j := by
  rcases p.cutting with ⟨_,w⟩|⟨_,w⟩
  · rw [w] at l
    have y := e.high.1.earlier u.valid (Nat.lt_of_le_of_lt h.left p.base) l
    exact Nat.le_of_not_lt (fun t => e.high.2 ⟨_,t,y.trans (.inr p.hit)⟩)
  · omega

theorem end_info (h : p.Pick c L) (l : p.cutAt ≤ u.last)
    (e : Division A B c L u.last) :
    p.Keep ∧ ¬ p.More ∧ p.Seam ∧ ¬Tall A (u.last+1) u.a (u.H.lip u.a) := by
  have lt := h.left
  have t : p.Keep := by
    rcases p.cutting with ⟨v,_⟩|⟨_,v⟩
    · exact v
    omega
  have no : ¬p.More := e.high.skip u.valid (Nat.lt_of_le_of_lt lt p.base)
    (Nat.le_of_lt p.path.lt)
  refine ⟨t,no,(t.resolve_left no).1,?_⟩
  rcases Nat.eq_or_lt_of_le lt with q|q
  · have cap : L ≤ u.H.lip u.a := by
      cases h with
      | low v _ => exact (Extra.low p v).smaller.le.trans (Addr.lip_le _ _)
      | inherited _ w => exact False.elim (w.2.1.ne q)
      | direct => exact le_rfl
    subst c
    rintro ⟨v,r,i,k,b,w,z⟩
    exact e.high.2 ⟨_,r,i,k,b,cap.trans_lt w,z⟩
  intro w
  have v := Nat.le_trans (Nat.le_of_lt p.base) (Nat.le_of_lt p.path.lt)
  exact e.high.skip u.valid q v (w.at_start u.valid (Nat.lt_succ_of_le v)).path

theorem support (h : p.Pick c L) (l : p.cutAt ≤ j) (e : Division A B c L j) :
    SupportAt B u.X c u.a u.d := by
  have same : Same A u.X (u.a+1) := u.start.restrict
    (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_lt p.base) (Nat.le_of_lt p.hit.lt)))
  cases h with
  | inherited _ w => exact .inl w.2.1
  | low v _ =>
    rcases Nat.eq_or_lt_of_le (Extra.left p v) with r|r
    · refine .inr ⟨r.symm,Secured.of_bit ?_ (Extra.low p v).2.2 ?_⟩
      · have t := e.same
        rw [r] at t;exact t.trans same
      · have t := e.no_high
        rw [r] at t;exact t
    exact .inl r
  | direct _ quiet high =>
    refine .inr ⟨rfl,Secured.of_predecessor e.valid (Nat.lt_succ_self _) e.no_high ?_
      u.root (e.same.trans (u.prior.restrict u.root.left)) (u.clash.seam (Nat.le_refl _))⟩
    intro w
    obtain ⟨deg,z,r,_⟩ := (alert_iff e.valid (Nat.lt_succ_self _)).mp w
    exact quiet ((alert_iff u.valid p.first).mpr
      ⟨deg,z,e.pull_risk u.valid p.first l (Nat.le_of_lt z) r,p.tall_used high⟩)

theorem protected_row (h : p.Pick c L) (l : p.cutAt ≤ j)
    (e : Division A B c L j) (v : p.Extra) (w : p.K.q ≤ c) :
    ¬Risk B (c+1) p.K := by
  have t := Nat.lt_of_le_of_lt h.left p.first
  cases h with
  | low => exact e.no_high
  | inherited avoid _ | direct avoid _ _ => exact fun z => avoid v (e.pull_risk u.valid t l w z)

theorem change (h : p.Pick c L) (l : p.cutAt ≤ j) (e : Division A B c L j) :
    ∃ W, Paste B p.F W (c+1) ∧ Change A W u.x := by
  refine p.split_change e h.left (h.within l e) (h.support l e) ?_ ?_
  · exact fun _ y deg b m r => h.protected_row l e (.inl ⟨⟨y,deg,b⟩,m⟩) r
  rintro rfl
  obtain ⟨keep,no,sg,low⟩ := h.end_info l e
  refine ⟨sg,?_⟩
  intro y deg b m r
  have v : p.Low := ⟨y,deg,(p.old.down_same u.axis).mp b⟩
  apply h.protected_row l e _ r
  by_cases z : u.X p.K u.anchor u.last
  · exact .inr ⟨⟨v,sg,z,m⟩,keep,no,low⟩
  exact .inl ⟨v,z⟩

end Pick
end Plan

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.Pick.change
