import FixedMark

/-! # Excluding a spurious old row at the two split endpoints -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace FixedMark
variable (w : FixedMark A B d i J r a H g x)
include w

theorem left_face (l : a < t) (u : t ≤ x) (b : B k q d (t+1)) (n : ¬B k q i (t+1)) :
    LastIn B i (t+1) ∧ ∀ ⦃L s z⦄, Peak B (t+1) L s z → z ≤ d := by
  have z := w.lt_a
  have e := (w.div.prefix_bit l u z).mp b
  have g : ¬A k q i t := by
    intro h
    apply n
    rcases Nat.eq_or_lt_of_le w.left with h'|h'
    · have e' := w.prev.label.high (w.prev.parent.height w.ord
        (Nat.le_of_lt (Nat.lt_of_le_of_lt w.left l)) e)
      have a' := w.above h'
      have p : r ≤ renew d i r := by
        have := le w.prev.label.bit
        have := w.first
        unfold renew;split <;> omega
      rw [h'] at h ⊢
      exact (w.div.middle_bit l u).mpr
        ⟨((at_row h).change w.div.same (Nat.lt_succ_self _)).down w.div.link (by omega),h⟩
    exact (w.div.prefix_bit l u h').mpr h
  obtain ⟨a',v⟩ := w.prev.face (w.past l u) e g
  refine ⟨w.early_last l u a',?_⟩
  intro K q' j h
  obtain ⟨_,_,_,p⟩ := (touch e).peak
  have le' := v p
  obtain ⟨_,_,s,_,b'⟩ := w.div.give_top l u p
  have eq := (h.unique s).2.2
  rcases b' with t'|⟨_,_⟩
  · rw [push_left _ (Nat.lt_of_le_of_lt le' z)] at t';omega
  omega

/-- An old-root label at the clone cannot have been introduced by
lowering a higher row to its predecessor at the end of the split. -/
theorem old_at_new (b : A k d d i) (l : a < t) (u : t ≤ x)
    (v : Edge B (a+1) (t+1) k d) : Edge A a t k d := by
  have z := w.lt_a
  have q := w.div.old_image l u v.bit
  rw [pull_left 1 (Nat.le_of_lt z),pull_gap (by omega) (Nat.le_refl _)] at q
  have r' := w.prev.available w.ord w.holds w.live_a q
  refine w.prev.parent.no_gap w.ord w.left q r' ?_
  intro e
  have n : ¬B k (push a 1 i) (push a 1 a) (t+1) := by
    intro y
    rw [push_base] at y
    have := v.high y
    have := w.first
    have hi : i ≤ push a 1 i := by unfold push;split <;> omega
    omega
  obtain ⟨e',y,s,j,h,f⟩ := w.div.image_miss l u e n
  subst t
  rcases f with ⟨v',s',b'⟩|⟨_,_,_,_,g'⟩
  · subst i;subst s
    have l' := (h.old.high e).2.2 rfl rfl
    have j' : j = a := by
      by_contra v'
      have z : a < j := by
        have := h.top.root_le;omega
      obtain ⟨Y,p,g'⟩ := h.info
      have m := (shift_image p (Nat.lt_succ_self _)).mpr e
      rw [push_base,push_right _ (Nat.le_of_lt l)] at m
      have r' := (g'.trim.pre (Nat.succ_lt_succ l)).mp b'
      have t' := g'.trim.iff.mpr (show Y k a (a+1) (x+1) ∧ Under k a (a+1) k a j from
        ⟨refine m r',.inr ⟨rfl,.inr ⟨rfl,z⟩⟩⟩)
      have := v.high t';omega
    rcases h.place with g'|⟨_,_,_,_,u'⟩
    · unfold push at g';split at g' <;> omega
    exact w.end_not_top b u' ⟨_,h.old⟩
  exact w.end_not_top b g' ⟨_,h.old⟩

theorem old_at_cut (l : a < t) (u : t ≤ x)
    (v : Edge B a (t+1) k d)
    (m : ¬Edge A d i k d ∨ TallAt B a k d (t+1)) (b : A k d d i) :
    Edge A a t k d := by
  have z := w.lt_a
  obtain ⟨s,e⟩ := (w.div.middle_bit l u).mp v.bit
  have h := w.div.cap s
  have q : k < H ∨ k = H ∧ d < g := by
    by_contra f
    obtain ⟨eq,eq'⟩ : k = H ∧ d = g := by omega
    subst H;subst g
    rcases m with m|m
    · apply m
      refine ⟨b,?_⟩
      intro J q' v'
      have := le v'
      by_cases l' : k < J
      · exact False.elim (w.static (high_iff_tall.mpr
          ⟨_,_,_,v',.inl l',w.holds⟩))
      omega
    exact w.div.no_high ⟨_,by omega,m⟩
  have p := w.prev.available w.ord w.holds w.live_a e
  apply w.prev.parent.no_gap w.ord w.left e p
  intro v'
  have f : k < H ∨ k = H ∧ i ≤ g := by
    have c := w.parent.no_root w.div.valid w.div.link (Nat.le_trans w.left (Nat.le_succ _))
    omega
  have g' := (p.change w.div.same (Nat.lt_succ_self _)).down w.div.link f
  have := v.high ((w.div.middle_bit l u).mpr ⟨g',v'⟩)
  have := w.first;omega

end FixedMark

end OneY.Normalization.Table
