import LowMap
import TableRank
import VirtualRank

/-! # Rank inequalities for aligned peaks and low returns of unequal widths -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A X : Table} {x y K r L s v z d : Nat} {f : Stretch}

/-- The two peaks need not have the same row. A grouped correspondence
of the lowered diagrams below every common border suffices. -/
theorem copies_le (p : Peak A x K r y) (u : Peak X v L s z)
    (w : A.n = x+1) (w' : X.n = v+1)
    (h : ∀ {B C n}, Tiles p.down B y x n → Tiles u.down C z v n →
      ∃ f : Stretch, Packed B C f (border x y n+1) ∧ f (border x y n) = border v z n) :
    A.rho ≤ X.rho := by
  apply le_of_children
  intro D a
  obtain ⟨n,B,t,l,b⟩ := p.at_end w a
  obtain ⟨E,e,m,C,c,j⟩ := u.move w' n
  obtain ⟨g,gv,eq⟩ := h t c
  suffices Into D E from lt_of_le_of_lt this.le (step_lt e)
  refine ⟨g.up,?_,fun h _ => g.strict h,?_⟩
  · intro i r'
    rw [m,← eq]; exact g.strict (l ▸ r')
  · intro k q i a t' f
    have qa : a < border x y n := l ▸ t'
    exact (j (by rw [← eq]; exact g.strict qa)).mpr
      ((gv.image (Nat.lt_succ_of_lt qa)).mpr ((b qa).mp f))

theorem aligned_le (p : Peak A x K r y) (u : Peak X (f x) L s (f y))
    (w : A.n = x+1) (w' : X.n = f x+1) (l : f.Linear y)
    (h : Packed p.down u.down f (x+1)) : A.rho ≤ X.rho :=
  copies_le p u w w' (fun t c => ⟨f,t.exact p u l h c,linear_border l p.left _⟩)

theorem low_le (p : Peak A x K r y) (u : Peak X (x+d) L s y)
    (w : A.n = x+1) (w' : X.n = x+d+1)
    (link : u.down L s y (y+d)) (h : Slide p.down u.down y d (x+1))
    (pre : Same p.down u.down (y+1)) : A.rho ≤ X.rho := by
  apply copies_le p u w w'
  intro B C n t c
  obtain ⟨f,g,z,_⟩ := low_map p u link h pre t c
  exact ⟨f,g,z⟩

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.low_le
#print axioms OneY.Normalization.Table.aligned_le
