import Ending

/-! # All five clauses for the mark created by a split -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace Division
variable (v' : Division A B a H g x)
include v'

theorem closed (l : a < i) (u : i ≤ x+1) (b : Touch B i j) : j ≤ x+1 := by
  obtain ⟨_,_,v⟩ := v'.skipped
  have z := v'.left
  obtain ⟨_,_,h⟩ := b
  exact Nat.le_of_not_lt fun d => v.free l (by omega) (by omega) h

theorem stops (l : a < i) (u : i ≤ x+1) : LastIn B i (x+1) :=
  fun b => Nat.not_succ_le_self _ (v'.closed l u b)

theorem clone : Child B a (a+1) :=
  ⟨touch v'.link,fun l t => Nat.not_le_of_lt t.lt l⟩

theorem self_edge : Edge B a (a+1) H g := ⟨v'.link,fun ⦃_ _⦄ b => v'.cap b⟩

theorem high_child (o : Ordered A) (h : Child B (a+1) b) :
    TallAt B (a+1) H (renew a (a+1) g) b := by
  have l := h.path.lt
  have w := v'.closed (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_of_lt v'.left)) h.path
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have l' : a < j := by omega
  have u : j ≤ x := by omega
  have e : Child A a j := by
    refine ⟨(v'.high.1.earlier o l' u).path,?_⟩
    intro i t c
    exact h.last (Nat.succ_lt_succ t) (v'.carry t u c)
  obtain ⟨k,q,p,b'⟩ := (v'.high.1.earlier o l' u).of_child o e (.inl rfl)
  have y : B k (push a 1 q) (a+1) (j+1) := by
    rcases Nat.eq_or_lt_of_le u with eq|eq
    · subst j
      obtain ⟨_,_,_,_,_,c⟩ := v'.ending
      rw [← push_base a 1]
      by_contra z
      obtain ⟨k0,q0,t⟩ := c.lost v'.left p z
      have b : B k q a (a+1) := by
        rcases t with ⟨h,_,t⟩|⟨_,_,_,t,_⟩
        · rwa [h]
        exact t
      have := v'.cap b;omega
    have t := (shift_image v'.slide eq).mpr p
    rwa [push_base,push_right _ (Nat.le_of_lt l')] at t
  refine ⟨_,_,_,y,?_,.inl rfl⟩
  have := le p
  unfold renew push;split <;> split <;> omega

theorem old_image (l : a < j) (w : j ≤ x) (b : B k q i (j+1)) :
    A k (pull a 1 q) (pull a 1 i) j := by
  rcases Nat.eq_or_lt_of_le w with e|e
  · subst j
    obtain ⟨_,_,_,_,_,c⟩ := v'.ending
    exact c.under v'.left b
  rw [← push_right 1 (Nat.le_of_lt l)] at b
  exact v'.slide.under b e (Stretch.shift_thin l 1 (lt b))

theorem image_miss (l : a < j) (w : j ≤ x) (e : A k q i j)
    (n : ¬B k (push a 1 q) (push a 1 i) (j+1)) :
    j = x ∧ ∃ y s z, Ending A B a x k q y s z ∧
      ((q = a ∧ s = a ∧ B k a a (a+1)) ∨
        (i = a ∧ y = a ∧ z = a ∧ B k q a (a+1) ∧ ¬Risk A (x+1) q k)) := by
  rcases Nat.eq_or_lt_of_le w with eq|eq
  · subst j
    obtain ⟨K,r,y,s,z,c⟩ := v'.ending
    obtain ⟨u,g,b⟩ := c.lost l e n
    subst K;subst r
    exact ⟨rfl,y,s,z,c,b⟩
  have t := (shift_image v'.slide eq).mpr e
  rw [push_right _ (Nat.le_of_lt l)] at t;exact False.elim (n t)

theorem face_clone : Faces B a (a+1) := by
  intro t k q w b n
  have l := w.lt
  have r' := le b
  have m := v'.closed (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_of_lt v'.left)) w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have e := v'.old_image (by omega : a < j) (by omega) b
  rw [pull_left _ r',pull_left _ (Nat.le_refl _)] at e
  have g : B k q a (a+1) :=
    v'.clone.height v'.valid (by omega) b
  by_cases y : B k (push a 1 q) (push a 1 a) (j+1)
  · have f := y
    rw [push_base] at f
    rcases Nat.eq_or_lt_of_le r' with t'|t'
    · subst q;rw [push_base] at f;exact False.elim (n (refine f g))
    rw [push_left _ t'] at f
    exact False.elim (n f)
  obtain ⟨t',r,s,z',h,c⟩ := v'.image_miss (by omega) (by omega) e y
  subst j
  refine ⟨v'.stops (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_of_lt v'.left)),?_⟩
  intro L q' t' p
  obtain ⟨_,_,u⟩ := p.unique h.top
  rcases c with ⟨t',s',_⟩|⟨_,_,b',_⟩
  · subst q;subst s
    by_cases e' : z' ≤ a
    · omega
    obtain ⟨Y,v,g0⟩ := h.info
    have u' : Y k a (a+1) (x+1) := by
      have g' := (shift_image v (Nat.lt_succ_self _)).mpr e
      rw [push_base,push_right _ (Nat.le_of_lt v'.left)] at g'
      exact refine g' ((g0.trim.pre (Nat.succ_lt_succ v'.left)).mp g)
    exact False.elim (n (g0.trim.iff.mpr ⟨u',.inr ⟨by omega,.inr ⟨by omega,by omega⟩⟩⟩))
  omega

theorem clone_rows : OldRows B a (a+1) := by
  intro k j t w l h e
  have m := v'.closed (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_of_lt v'.left)) h
  have z := h.lt
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have b := v'.old_image (by omega : a < u) (by omega) e.bit
  rw [pull_left _ (Nat.le_refl _)] at b
  have n : ¬ B k (push a 1 a) (push a 1 (pull a 1 j)) (u+1) := by
    rw [push_base]
    have g : push a 1 (pull a 1 j) = j := by unfold pull push; split <;> (try split) <;> omega
    rw [g]
    exact fun t' => by have := e.high t';omega
  obtain ⟨r,_,s,_,f,_⟩ := v'.image_miss (by omega) (by omega) b n
  subst u
  have u' := f.lower rfl w
  subst s
  have l' := v'.stops (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_of_lt v'.left))
  exact ⟨fun _ => ⟨l',_,f.top⟩,fun _ => ⟨l'.leaf (.inr h),_,f.top⟩⟩

theorem high_end (o : Ordered A) (b : B k a a (a+1)) :
    EndAt B (a+1) k (a+1) (x+1) := by
  have v := v'.left
  have c := v'.cap b
  have f : k < H ∨ k = H ∧ a+1 ≤ renew a (a+1) g := by
    have := le v'.link
    unfold renew; split <;> omega
  obtain ⟨_,e,w⟩ := v'.end_path.child
  exact ⟨((v'.high_child o e).lower_key f).trans w,by
    rintro ⟨_,l,u⟩
    have := v'.closed (Nat.lt_succ_self a) (Nat.succ_le_succ (Nat.le_of_lt v)) u.path
    omega⟩

theorem shield_clone (o : Ordered A) : Shields B a (a+1) := by
  intro k t b e y
  have := e.unique (v'.high_end o b)
  subst t
  obtain ⟨K,r,_,s,_,h⟩ := v'.ending
  obtain ⟨_,u⟩ := y
  obtain ⟨v,w,_⟩ := u.unique h.top
  subst K;subst s
  rcases h.row with f|⟨_,f,_⟩
  · have g' : r = a := by unfold push at f;split at f <;> omega
    have := h.lower g' b;omega
  omega

theorem mark (o : Ordered A) (l : Static A a H g) : Mark B a (a+1) H g :=
  ⟨v'.clone,v'.self_edge,l.change v'.same (Nat.lt_succ_self _),
    fun ⦃_⦄ c _ => v'.high_child o c,v'.face_clone,v'.clone_rows,v'.shield_clone o⟩

end Division

end OneY.Normalization.Table
