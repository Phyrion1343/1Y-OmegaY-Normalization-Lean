import ScaleOrigins

/-!
A correction is bounded by the full moved column in the reverse comparison. This suffices to pull all tests back to the old branch.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

theorem Over.plus (h : Over B r d j) (z : Same B Y (j+d))
    (u : AtMost B Y (j+d)) : Over Y r d j := by
  obtain ⟨C,v,t,f⟩ := h.failed
  have g := h.width
  exact ⟨g,h.start,C,v.source (z.symm.restrict (by omega)),t.trans z,f.trans_dom u⟩

theorem Trimmed.over (h : Trimmed B Y a x K y L z)
    (l : j+d ≤ x+1) (w : Over B r d j) : Over Y r d j := by
  rcases l.eq_or_lt with e|e
  · exact w.plus (e.symm ▸ h.pre) (e.symm ▸ h.below)
  exact w.change (h.pre.symm.restrict e)
namespace Division
variable (v' : Division A B a H x)
include v'
theorem old_cover (l : a ≤ i) (u : t ≤ x) (b : B k (i+1) (t+1)) :
    ∃ g, A g i t ∧ k ≤ g.map (μ) := by
  have e := Nat.lt_of_succ_lt_succ (lt b)
  have r := l.trans_lt e
  rcases u.eq_or_lt with z|z
  · subst t
    obtain ⟨_,_,_,_,q⟩ := v'.ending
    obtain ⟨_,m,f⟩ := q.info
    have g := f.trim.right (i:=i+1) (Nat.lt_succ_of_le l) b
    rw [← push_right l,← push_right r.le] at g
    exact m.at_image (Nat.lt_succ_self _) g
  rw [← push_right l,← push_right r.le] at b
  exact v'.slide.at_image z b

theorem pull_return (h : Over B (r+1) d (j+1)) (l : a ≤ r) (w : j+d ≤ x) :
    Over A r d j := by
  obtain ⟨_,_,_,_,e⟩ := v'.ending
  obtain ⟨Y,z,f⟩ := e.info
  exact Slide.pull_over (z.restrict (Nat.succ_le_succ w)) l (f.trim.over (by omega) h)

theorem carry_pass (l : a ≤ i) (u : t ≤ x) (p : Passed A i K t) :
    Passed B (i+1) (K.map (μ)) (t+1) := by
  intro r d j y w e h
  have z := h.start
  have y' := h.width
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h' := v'.pull_return h (by omega) (by omega)
  refine p (by omega) (by omega) ?_ h'
  intro eq
  have g := e (congrArg Nat.succ eq)
  rw [show r.succ+d = r+d+1 by omega] at g
  exact v'.old_map l (by omega) g

theorem route (_o : Ordered A) (l : a ≤ i) (w : t ≤ x) :
    Touch B (i+1) (t+1) ↔ Touch A i t := by
  constructor
  · rintro ⟨k,v⟩
    obtain ⟨_,m,_⟩ := v'.old_cover l w v
    exact touch m
  intro v
  rcases Nat.eq_or_lt_of_le l with l|l
  · subst i
    exact v'.path v.lt w
  exact v'.carry l w v

theorem route' (o : Ordered A) (l : a ≤ i) (w : t ≤ x) :
    Contains B (i+1) (t+1) ↔ Contains A i t := by
  unfold Contains;simp only [Nat.succ.injEq,v'.route o l w]

theorem branch (o : Ordered A) (l : a ≤ i) (w : t ≤ x) :
    Child B (i+1) (t+1) ↔ Child A i t := by
  constructor
  · exact fun h => ⟨(v'.route o l w).mp h.path,
      fun u e => h.last (Nat.succ_lt_succ u)
        ((v'.route o (Nat.le_trans l (Nat.le_of_lt u)) w).mpr e)⟩
  intro h
  refine ⟨(v'.route o l w).mpr h.path,?_⟩
  intro j m e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact h.last (by omega) ((v'.route o (by omega) w).mp e)

theorem leaf (o : Ordered A) (l : a ≤ i) (w : i ≤ x) :
    Live B (i+1) ↔ Live A i := by
  rcases Nat.eq_or_lt_of_le w with e|e
  · subst i
    exact iff_of_false ((v'.stops (show a < x+1 by omega) (Nat.le_refl _)).leaf (.inl rfl))
      ((v'.high.skip o v'.left (Nat.le_refl _)))
  exact v'.route o l e

theorem ends (o : Ordered A) (l : a ≤ i) (w : i ≤ t) (e : t ≤ x)
    (h : LastIn A i t) : LastIn B (i+1) (t+1) := by
  rcases Nat.eq_or_lt_of_le e with g'|g'
  · subst t;exact v'.stops (by omega) (by omega)
  exact fun b => h ((v'.route o l g').mp b)
end Division

end Table

end OmegaY.Normalization.Scale
