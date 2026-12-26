import Trimmed

/-! # The row and endpoint selected at the end of a split -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

/-- A terminal correction either retains the whole image, selects
the old root row immediately before it, or stops at the old column. -/
structure Finish (A X Y : Table) (a x K r y s z : Nat) : Prop where
  trim : Trimmed X Y (x+1) K s z
  row : s = push a 1 r ∨ (r = a ∧ s = a ∧ X K a a (a+1))
  lower : r = a → X K a a (a+1) → s = a
  place : z = push a 1 y ∨ (y = a ∧ z = a ∧ r = s ∧ X K r a (a+1) ∧ ¬Risk A (x+1) r K)
  special : y = a → X K r a (a+1) →
    (s = r ∧ (z = a ∨ Risk A (x+1) r K))

theorem Slice.finish {p : Peak F x K r y} {b : Peak X (x+1) k q i}
    (v : Slice p X Z Y a 1) (h : Joint A X Z b a K r y) :
    ∃ s z, Finish A X Y a x K r y s z := by
  rcases h with ⟨e,u⟩|⟨ya,g,m,t,w⟩
  · by_cases h' : y = a ∧ X K r a (a+1)
    · obtain ⟨ty,g⟩ := h';subst y
      have l := v.low_hit g
      obtain ⟨hk,hq,hi⟩ := Slice.lost b l (by rw [e];exact v.floor_low); subst k;subst q;subst i
      have f := u rfl g (fun z => by have := (b.high z).2.2 rfl rfl;omega)
      rcases Nat.eq_or_lt_of_le p.root_le with t|t
      · refine ⟨_,_,v.cap_early b g,.inr ⟨t,t,?_⟩,fun _ _ => t,
          .inr ⟨rfl,rfl,rfl,g,f⟩,fun _ _ => ⟨rfl,.inl rfl⟩⟩
        subst r;exact g
      exact ⟨_,_,v.cap_early b g,.inl (push_left _ t).symm,
        fun z => False.elim (Nat.ne_of_lt t z),.inr ⟨rfl,rfl,rfl,g,f⟩,
        fun _ _ => ⟨rfl,.inl rfl⟩⟩
    have chooseRow : ∀ s, X K s (push a 1 y) (x+1) → pull a 1 s = r →
        Peak X (x+1) K s (push a 1 y) := by
      intro t l g
      obtain ⟨hk,hq,hi⟩ := Slice.lost b l (by rw [e];exact v.floor_miss g); subst k;subst q;subst i
      exact b
    have l := v.hit (fun z g => h' ⟨z,g⟩)
    by_cases u' : r = a ∧ X K a a (a+1)
    · obtain ⟨ta,g⟩ := u';subst a
      have m : X K r (push r 1 y) (x+1) := by
        rcases l with l|⟨_,_,l⟩
        · rw [push_base] at l;exact refine l g
        exact l
      exact ⟨_,_,v.cap_same (chooseRow _ m (pull_left _ (Nat.le_refl _)))
        (by rw [push_base];omega),.inr ⟨rfl,rfl,g⟩,fun _ _ => rfl,.inl rfl,
        fun q h => False.elim (h' ⟨q,h⟩)⟩
    have m := l.resolve_right fun v => u' ⟨v.1,v.2.1⟩
    exact ⟨_,_,v.cap_same (chooseRow _ m (pull_push _ _ _)) (Nat.le_refl _),.inl rfl,
      fun l g => False.elim (u' ⟨l,g⟩),.inl rfl,fun q h => False.elim (h' ⟨q,h⟩)⟩
  subst y
  obtain ⟨hk,hq,hi⟩ := Slice.lost b m t; subst k;subst q;subst i
  have b' : Peak X (x+1) K r (push a 1 a) := by rw [push_base];exact b
  have trim := v.cap_same b' (by unfold push;split <;> omega)
  rcases Nat.eq_or_lt_of_le p.root_le with z|z
  · refine ⟨_,_,trim,.inr ⟨z,z,?_⟩,fun _ _ => z,.inl rfl,fun _ _ => ⟨rfl,.inr w⟩⟩
    subst r;exact g
  exact ⟨_,_,trim,.inl (push_left _ z).symm,fun q => False.elim (Nat.ne_of_lt z q),
    .inl rfl,fun _ _ => ⟨rfl,.inr w⟩⟩

end OneY.Normalization.Table
