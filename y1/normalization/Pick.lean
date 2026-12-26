import SplitUse

/-! # Priority of the three split tests -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat} {u : Gate A} {c L s : Nat}

theorem Division.no_high (e : Division A B c H g x) : ¬Tall B (c+1) c H g := by
  rintro ⟨_,_,_,k,q,b,w,_⟩
  have := e.bound_at b;omega

theorem Division.no_risk (e : Division A B c H g x) : ¬Risk B (c+1) c H := by
  rintro ⟨_,_,_,q,b,_⟩
  have := e.bound_at b;omega

theorem EndAt.skip (e : EndAt A c H g x) (o : Ordered A)
    (l : c < a) (w : a ≤ x) : ¬Touch A a (x+1) :=
  fun t => e.2 ⟨_,Nat.le_refl _,(e.1.earlier o l w).trans (.inr t)⟩

namespace Plan

/-- The order in which a previous test can be overridden is
equivalent to checking the three alternatives in this order. -/
inductive Pick (p : Plan u) : Nat → Nat → Nat → Prop
  | low (cause : p.Extra) (risk : Risk A p.cutAt p.r p.K) : Pick p p.r p.K p.r
  | inherited (skip : p.Extra → ¬Risk A p.cutAt p.r p.K)
      (alert : RootAlert A p.cutAt u.a u.H u.g) : Pick p u.g u.H u.g
  | direct (skip : p.Extra → ¬Risk A p.cutAt p.r p.K)
      (quiet : ¬RootAlert A p.cutAt u.a u.H u.g)
      (high : Tall A p.cutAt u.a u.H u.g) : Pick p u.a u.H u.g

variable (p : Plan u)

theorem pick : p.Plain p.cutAt ∨ ∃ c L s, p.Pick c L s := by
  by_cases e : p.Extra → ¬Risk A p.cutAt p.r p.K
  · by_cases h : RootAlert A p.cutAt u.a u.H u.g
    · exact .inr ⟨_,_,_,.inherited e h⟩
    by_cases t : Tall A p.cutAt u.a u.H u.g
    · exact .inr ⟨_,_,_,.direct e h t⟩
    exact .inl ⟨t,h,e⟩
  have a : p.Extra := Classical.byContradiction fun v => e fun z => False.elim (v z)
  exact .inr ⟨_,_,_,.low a (Classical.byContradiction fun v => e fun _ => v)⟩

theorem Extra.low (h : p.Extra) : p.Low :=
  h.elim (fun v => v.1) (fun v => v.1.1)

theorem Extra.left (h : p.Extra) : p.r ≤ u.a :=
  Nat.le_trans p.top.root_le (Nat.le_of_eq (Extra.low p h).1)

theorem cutting : (p.Keep ∧ p.cutAt = p.b) ∨ (¬p.Keep ∧ p.cutAt = u.last+1) := by
  by_cases h : p.Keep
  · exact .inl ⟨h,if_pos h⟩
  exact .inr ⟨h,if_neg h⟩

theorem tall_used (t : Tall A p.cutAt u.a u.H u.g) :
    Uses A p.cutAt u.a u.H u.g := by
  obtain ⟨b,k,q,c,z,w,hi⟩ := (t.at_start u.valid p.first).direct u.valid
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
  exact ⟨b,Nat.le_of_eq e.symm,bit_below u.prior.symm u.root.left u.root.bit w (by omega)⟩

namespace Pick
variable {p}

theorem left (h : p.Pick c L s) : c ≤ u.a := by
  cases h with
  | low v _ => exact Extra.left p v
  | inherited _ v => exact Nat.le_of_lt v.1
  | direct => exact Nat.le_refl _

theorem found (h : p.Pick c L s) : Tall A p.cutAt c L s := by
  cases h with
  | low _ v => exact risk_tall.mp v
  | inherited _ v =>
    obtain ⟨_,j,l,t,_⟩ := v
    exact risk_tall.mp ⟨j,l,t⟩
  | direct _ _ v => exact v

theorem build (h : p.Pick c L s) :
    ∃ j B, p.cutAt ≤ j ∧ Division A B c L s j := by
  obtain ⟨j,l,e⟩ := h.found.last
  have v : s = c ∨ A L s s c := by
    cases h with
    | low => exact .inl rfl
    | inherited => exact .inl rfl
    | direct =>
      rcases Nat.eq_or_lt_of_le u.root.root_le with t|t
      · exact .inl t
      exact .inr ((u.prior u.root.left).mpr (source u.root.bit t))
  obtain ⟨B,d⟩ := Division.build u.valid e v
  exact ⟨j,B,l,d⟩

end Pick
end Plan

end OneY.Normalization.Table
