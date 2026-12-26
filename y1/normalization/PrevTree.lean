import CloneEdge
import Routes
import Origins

/-! # Transport of intervals and returns inside the moved branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem Over.plus (h : Over B r d j) (z : Same B Y (j+d))
    (u : ∀ ⦃k q i⦄, B k q i (j+d) → Y k q i (j+d)) : Over Y r d j := by
  obtain ⟨C,v,t,f⟩ := h.failed
  have g := h.width
  refine ⟨g,h.start,C,v.congr (z.restrict (by omega)),t.trans z,?_⟩
  rcases compare_cols B (j+d) Y (j+d) (j+d) with l|l|l
  · exact f.change_right (z.extend l).symm
  · exact f.trans l t
  obtain ⟨_,_,_,_,b,n,_⟩ := l
  exact False.elim (n (u b))

theorem Trimmed.over (h : Trimmed B Y t K r y)
    (l : j+d ≤ t) (w : Over B a d j) : Over Y a d j := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst t;exact w.plus h.pre (fun ⦃_ _ _⦄ v => (h.iff.mp v).1)
  exact w.change (h.pre.symm.restrict e)

namespace Division
variable (v' : Division A B a H g x)
include v'
local notation "μ" => push a 1

theorem pull_return (h : Over B (r+1) d (j+1)) (l : a ≤ r) (w : j+d ≤ x) :
    Over A r d j := by
  obtain ⟨_,_,_,_,_,e⟩ := v'.ending
  obtain ⟨Y,z,f⟩ := e.info
  exact Slide.pull_over (z.restrict (Nat.succ_le_succ w)) l (f.trim.over (by omega) h)

theorem carry_pass (l : a ≤ i) (u : t ≤ x) (p : Passed A i K q t) :
    Passed B (i+1) K (μ q) (t+1) := by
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
  have b := v'.old_image (by omega : a < r+d) (by omega) g
  rw [pull_push,← push_right 1 l,pull_push] at b
  exact b

theorem route (_o : Ordered A) (l : a ≤ i) (w : t ≤ x) :
    Touch B (i+1) (t+1) ↔ Touch A i t := by
  constructor
  · rintro ⟨k,q,v⟩
    have z := lt v
    have y := v'.old_image (by omega : a < t) w v
    rw [← push_right 1 l,pull_push] at y
    exact touch y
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
namespace Division
variable (v' : Division A B a H g x)
include v'
local notation "μ" => push a 1

theorem preserve_bit (l : a < i) (u : t ≤ x) (b : A k q i t) :
    B k (μ q) (i+1) (t+1) ∨ (q = a ∧ B k a (i+1) (t+1)) := by
  by_cases h : B k (μ q) (μ i) (t+1)
  · rw [push_right _ (Nat.le_of_lt l)] at h;exact .inl h
  obtain ⟨e,y,s,z,f,g'⟩ := v'.image_miss (Nat.lt_trans l (lt b)) u b h
  subst t
  obtain ⟨v,m,w⟩ := g'.resolve_right (fun v => Nat.ne_of_lt l v.1.symm)
  subst q;subst s
  have il := (f.old.high b).2.2 rfl rfl
  have hz : i+1 ≤ z := by
    rcases f.place with z|⟨z,_⟩
    · rw [z,push_right _ (by omega : a ≤ y)];omega
    omega
  obtain ⟨Y,p,v⟩ := f.info
  have m := (shift_image p (Nat.lt_succ_self _)).mpr b
  rw [push_base,push_right _ (Nat.le_of_lt l),push_right _ (Nat.le_of_lt v'.left)] at m
  have t := (v.trim.pre (Nat.succ_lt_succ v'.left)).mp w
  exact .inr ⟨rfl,v.trim.iff.mpr ⟨refine m t,.inr ⟨rfl,.inr ⟨rfl,hz⟩⟩⟩⟩

theorem over_key (l : a < i) (u : t ≤ x) (w : a ≤ r) (b : A k q i t)
    (v : K < k ∨ K = k ∧ r < q) :
    ∃ q', B k q' (i+1) (t+1) ∧ (K < k ∨ K = k ∧ r+1 < q') := by
  rcases v'.preserve_bit l u b with h|⟨e,h⟩
  · exact ⟨_,h,v.imp_right fun z => ⟨z.1,by rw [push_right _ (by omega : a ≤ q)];omega⟩⟩
  exact ⟨_,h,by omega⟩

theorem pull_edge (l : a < i) (u : t ≤ x) (w : a ≤ r)
    (b : Edge B (i+1) (t+1) k (r+1)) : Edge A i t k r := by
  have it := b.bit
  have z := lt it
  have e := v'.old_image (by omega : a < t) u it
  rw [← push_right 1 (Nat.le_of_lt l),← push_right 1 w,pull_push,pull_push] at e
  refine ⟨e,?_⟩
  intro K q g'
  by_cases y : k < K ∨ k = K ∧ r < q
  · obtain ⟨_,f,s⟩ := v'.over_key l u w g' y
    have := b.high f;omega
  omega

theorem give_top (l : a < t) (u : t ≤ x) (b : Peak A t K r y) :
    ∃ q i, Peak B (t+1) K q i ∧ (q = μ r ∨ (r = a ∧ q = a)) ∧
      (i = μ y ∨ (y = a ∧ i = a)) := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · subst t
    obtain ⟨_,_,_,_,_,f⟩ := v'.ending
    obtain ⟨e1,e2,e3⟩ := b.unique f.old
    rw [e1,e2,e3]
    exact ⟨_,_,f.top,f.row.imp_right (fun v => ⟨v.1,v.2.1⟩),
      f.place.imp_right (fun v => ⟨v.1,v.2.1⟩)⟩
  have h := (v'.slide.restrict e).peak (Stretch.shift_thin l _) b
  rw [show (Stretch.shift a 1).up t = t+1 from push_right _ (Nat.le_of_lt l)] at h
  exact ⟨_,_,h,.inl rfl,.inl rfl⟩

theorem root_above (l : a < t) (u : t ≤ x) (w : a ≤ i)
    (f : Top A t K i) (b : B K (i+1) j (t+1)) : Top B (t+1) K (i+1) := by
  obtain ⟨_,z⟩ := f
  obtain ⟨q,y,v,r,_⟩ := v'.give_top l u z
  have := (v.high b).2.1 rfl
  rcases r with e|⟨_,_⟩
  · rw [push_right _ w] at e;rw [← e];exact ⟨_,v⟩
  omega
end Division

end OneY.Normalization.Table
