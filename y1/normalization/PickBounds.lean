import Pick

/-! # The program priorities imply the row bounds at every split -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V W : Table} {u : Gate A} {p : Plan u} {c L s j a K r k q x : Nat}

namespace Plan

theorem Low.smaller (h : p.Low) : p.K < u.H ∨ p.K = u.H ∧ p.r < u.g :=
  u.root.right_low (Nat.le_refl _) ((u.clash.seam (Nat.le_refl _)).mp h.2)

theorem Gate_start (v : Gate A) : Same v.X v.G (v.a+1) :=
  v.clash.same.restrict v.root.left

namespace Pick

theorem within (h : p.Pick c L s) (l : p.cutAt ≤ j) (e : Division A B c L s j) :
    u.last ≤ j := by
  rcases p.cutting with ⟨_,w⟩|⟨_,w⟩
  · rw [w] at l
    have y := e.high.1.earlier u.valid (Nat.lt_of_le_of_lt h.left p.base) l
    exact Nat.le_of_not_lt (fun t => e.high.2 ⟨_,t,y.trans (.inr p.hit)⟩)
  · omega

theorem end_info (h : p.Pick c L s) (l : p.cutAt ≤ u.last)
    (e : Division A B c L s u.last) :
    p.Keep ∧ ¬ p.More ∧ p.Seam ∧ ¬Tall A (u.last+1) u.a u.H u.g := by
  have lt := h.left
  have t : p.Keep := by
    rcases p.cutting with ⟨v,_⟩|⟨_,v⟩
    · exact v
    omega
  have no : ¬p.More := e.high.skip u.valid (Nat.lt_of_le_of_lt lt p.base)
    (Nat.le_of_lt p.path.lt)
  refine ⟨t,no,(t.resolve_left no).1,?_⟩
  rcases Nat.eq_or_lt_of_le lt with q|q
  · have cap : L < u.H ∨ L = u.H ∧ s ≤ u.g := by
      cases h with
      | low v _ => have := (Extra.low p v).smaller;omega
      | inherited _ w => have := w.1;omega
      | direct => exact .inr ⟨rfl,Nat.le_refl _⟩
    subst c
    rintro ⟨v,r,i,k,q',b,w,z⟩
    exact e.high.2 ⟨_,r,i,k,q',b,by omega,z⟩
  intro w
  have v := Nat.le_trans (Nat.le_of_lt p.base) (Nat.le_of_lt p.path.lt)
  exact e.high.skip u.valid q v (w.at_start u.valid (Nat.lt_succ_of_le v)).path

theorem support (h : p.Pick c L s) (l : p.cutAt ≤ j) (e : Division A B c L s j) :
    SupportAt B u.X c u.a u.d := by
  have same : Same A u.X (u.a+1) := u.start.restrict
    (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_lt p.base) (Nat.le_of_lt p.hit.lt)))
  cases h with
  | inherited _ w => exact .inl w.1
  | low v _ =>
    rcases Nat.eq_or_lt_of_le (Extra.left p v) with r|r
    · refine .inr ⟨r.symm,Secured.of_bit ?_ (Extra.low p v).2 ?_⟩
      · have t := e.same
        rw [r] at t;exact t.trans same
      · have t := e.no_high
        rw [r] at t ⊢;exact t
    exact .inl r
  | direct _ quiet high =>
    refine .inr ⟨rfl,Secured.of_predecessor e.valid (Nat.lt_succ_self _) e.no_high ?_
      u.root (e.same.trans (u.prior.restrict u.root.left)) (u.clash.seam (Nat.le_refl _))⟩
    intro w
    obtain ⟨z,r,_⟩ := (alert_iff e.valid (Nat.lt_succ_self _)).mp w
    exact quiet ((alert_iff u.valid p.first).mpr
      ⟨z,e.pull_risk u.valid p.first l (Nat.le_of_lt z) r,p.tall_used high⟩)

theorem protected_row (h : p.Pick c L s) (l : p.cutAt ≤ j)
    (e : Division A B c L s j) (v : p.Extra) (w : p.r ≤ c) :
    ¬Risk B (c+1) p.r p.K := by
  have t := Nat.lt_of_le_of_lt h.left p.first
  cases h with
  | low => exact e.no_risk
  | inherited avoid _ | direct avoid _ _ => exact fun z => avoid v (e.pull_risk u.valid t l w z)

theorem change (h : p.Pick c L s) (l : p.cutAt ≤ j) (e : Division A B c L s j) :
    ∃ W, Paste B p.F W (c+1) ∧ Change A W u.x := by
  refine p.split_change e h.left (h.within l e) (h.support l e) ?_ ?_
  · exact fun _ y b m r => h.protected_row l e (.inl ⟨⟨y,b⟩,m⟩) r
  rintro rfl
  obtain ⟨keep,no,sg,low⟩ := h.end_info l e
  refine ⟨sg,?_⟩
  intro y b m r
  have v : p.Low := ⟨y,(p.old.down_same u.axis).mp b⟩
  apply h.protected_row l e _ r
  by_cases z : u.X p.K p.r u.anchor u.last
  · exact .inr ⟨⟨v,sg,z,m⟩,keep,no,low⟩
  exact .inl ⟨v,z⟩

end Pick
end Plan

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Plan.Pick.change
