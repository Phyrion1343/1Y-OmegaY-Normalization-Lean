import Cross
import Saturated

/-! # Classifying all projections in a copy interval -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A D X Y : Table} {x K r y a d k q i j : Nat}

namespace Slice
variable {p : Peak A x K r y}
local notation "H" => Stretch.shift a d

/-- The two cases allowed by the lifted lower bound. -/
def Hit (X : Table) (a d x K r y : Nat) :=
  X K (push a d r) (push a d y) (x+d) ∨
    (r = a ∧ X K a a (a+d) ∧ X K a (push a d y) (x+d))

theorem hit (t : Slice p X D Y a d) (h : y = a → ¬ X K r a (a+d)) :
    Hit X a d x K r y := by
  obtain ⟨i,g⟩ := t.above.diff
  have e := t.pivot h g
  subst i
  obtain ⟨k,_,b,w⟩ := g.bit
  obtain ⟨e,j,k⟩ := t.at_root b w
  subst K
  exact t.saturated_row b j k

theorem proxy (t : Slice p X D Y a d) (h : Hit X a d x K r y) :
    Covered p X a d := by
  refine ⟨t.left,by rw [t.width];omega,t.cut,t.slide,?_⟩
  rcases h with z|⟨rfl,_,z⟩
  · refine ⟨(H).up r,⟨by rw [t.fx];exact z,?_⟩,.inl rfl⟩
    intro k q i u b
    rw [t.fx]
    exact ⟨t.image u b,(p.right_low u b).imp_right fun z' => ⟨z'.1,(H).strict z'.2⟩⟩
  · refine ⟨_,⟨by rw [t.fx];exact z,?_⟩,.inr ⟨rfl,rfl⟩⟩
    intro k q i u b
    rw [t.fx]
    refine ⟨t.image u b,(p.right_low u b).imp_right ?_⟩
    rintro ⟨e,l⟩
    exact ⟨e,by change push _ _ _ < _;rwa [push_left d l]⟩

variable {v : Peak A x K r a}

theorem low (t : Slice v X D Y a d) (h : X K r a (a+d)) : LowCover v X d :=
  ⟨t.pre,t.slide,h,t.low_hit h,fun l b => t.image l b⟩

theorem direct (t : Slice v X D Y a d) (h : X K r a (a+d)) (u : X K r (a+d) (x+d)) :
    Covered v X a d := by
  apply t.proxy
  rcases Nat.eq_or_lt_of_le v.root_le with e|e
  · subst r;exact .inr ⟨rfl,h,by rwa [push_base]⟩
  · exact .inl (by rwa [push_left _ e,push_base])

theorem classify (t : Slice p X D Y a d) :
    Covered p X a d ∨ (y = a ∧ X K r a (a+d) ∧ ¬ X K r (a+d) (x+d)) := by
  by_cases e : y = a ∧ X K r a (a+d)
  · obtain ⟨rfl,h⟩ := e
    by_cases r' : X K r (y+d) (x+d)
    · exact .inl (t.direct h r')
    · exact .inr ⟨rfl,h,r'⟩
  exact .inl (t.proxy (t.hit fun h g => e ⟨h,g⟩))

/-- A positive bit can be lost on decrement only when it is the
active bit. Earlier bits of the lowered column may instead increase. -/
theorem lost {Z : Table} {L s z b : Nat} (u : Peak Z b L s z)
    (h : Z k q i b) (g : ¬ u.down k q i b) : k = L ∧ q = s ∧ i = z := by
  rcases Nat.lt_or_ge i z with l|l
  · exact False.elim (g ((u.left_iff l).mpr ((branch (u.lower_path h
      (Nat.le_trans (le h) (Nat.le_of_lt l))) l).mp h)))
  obtain ⟨w,v,j⟩ : i = z ∧ k = L ∧ q = s :=
    Classical.byContradiction fun e => g ((u.right_iff l).mpr ⟨h,e⟩)
  exact ⟨v,j,w⟩

theorem down_above {L s z} (t : Slice p X D Y a d) (u : Peak X (x+d) L s z)
    (h : Short D (x+d) u.down (x+d) (x+d)) :
    Slice p u.down D Y a d := by
  have ax : a+1 ≤ x+d := by have := t.cut;omega
  have g := t.below
  have upper : Short u.down (x+d) Y (x+d) (x+d) := by
    rcases g with g|g
    · obtain ⟨i,k,q,l,b,c,e⟩ := u.short
      exact ⟨i,k,q,l,g.all.mp b,c,fun ⦃_ _ _⦄ h' w => (e h' w).trans g.all⟩
    · exact u.short.trans g u.down_same
  exact ⟨t.left,u.down_n,t.cut,t.pos,(u.down_same.restrict ax).trans t.pre,
    t.floor,t.ceil,t.start.trans u.down_same.symm,u.down_same.trans t.end',h,.inr upper,
    t.ordered.down u,fun ⦃_ _ _⦄ l b => (u.down_same t.anchor).mpr
      (t.filled l ((u.down_same t.anchor).mp b))⟩

end Slice

end OneY.Normalization.Table
