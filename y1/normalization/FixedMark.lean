import LeftPart

/-! # Old marks to the left of the cut, evaluated at the clone -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

/-- A mark whose two columns stay on the left of a split, together
with the facts provided by the controller and its choice of row. -/
structure FixedMark (A B : Table) (d i J r a H g x : Nat) : Prop where
  prev : Mark A d i J r
  ord : Ordered A
  div : Division A B a H g x
  holds : Contains A i a
  static : Static A a H g
  above : i = a → J < H ∨ J = H ∧ renew d i r < g
  off : OffPeak A d i x

namespace FixedMark
variable (w : FixedMark A B d i J r a H g x)
include w

theorem left : i ≤ a := w.holds.le
theorem first : d < i := w.prev.parent.path.lt
theorem lt_a : d < a := Nat.lt_of_lt_of_le w.first w.left
theorem start : i < a+1 := Nat.lt_succ_of_le w.left
theorem parent : Child B d i := w.prev.parent.change w.div.same w.start
theorem live_a : Live A a := w.div.high.1.path.live w.ord
theorem past (l : a < t) (u : t ≤ x) : Touch A i t :=
  (w.holds.trans (.inr (w.div.high.1.earlier w.ord l u).path)).to_touch (Nat.lt_of_le_of_lt w.left l)
theorem reaches : Touch B i (a+1) :=
  ((w.holds.change w.div.same (Nat.lt_succ_self _)).trans (.inr w.div.clone.path)).to_touch w.start
theorem reach_later (l : a < t) (u : t ≤ x) : Touch B i (t+1) :=
  w.reaches.trans (w.div.path l u)

theorem mark_high (b : A k d d i) : TallAt A i k i x := by
  rcases Nat.eq_or_lt_of_le w.left with l|l
  · have z := w.above l
    have := w.prev.at_renew b
    subst i;exact w.div.high.1.lower_key (by omega)
  have q := w.prev.grows.tall w.ord (w.holds.to_touch l) w.live_a
  exact (q.lower_key (w.prev.at_renew b)).trans (.inr w.div.high.1.path)

theorem end_not_top (b : A k d d i) (v : ¬Risk A (x+1) i k) : ¬ Top A x k i :=
  w.off b ⟨w.mark_high b,fun z => v (risk_tall.mpr z)⟩

theorem early_last (l : a < t) (u : t ≤ x) (e : LastIn A i t) : LastIn B i (t+1) := by
  rcases Nat.eq_or_lt_of_le u with t'|t'
  · subst t;exact fun b => e ((w.div.later_path w.left (Nat.lt_succ_self _)).mp b)
  exact False.elim (e (w.past (Nat.lt_succ_of_lt l) t'))

theorem through_clone (v : Contains B (a+1) t) (l : t ≤ x+1) : OffPeak B d i t := by
  intro k b e p
  have f := (w.div.same w.start).mp b
  have u : t = x+1 := by
    have g' := e.1.earlier w.div.valid w.start v.le
    have h := g'.trans (.inr w.div.end_path)
    exact Nat.le_antisymm l (Nat.le_of_not_lt fun z => e.2 ⟨_,z,h⟩)
  subst t
  apply w.off f ⟨w.mark_high f,?_⟩ (w.div.original_peak w.ord w.div.left (Nat.le_refl _) w.left p)
  rintro ⟨j,z,v⟩
  exact e.2 ⟨_,Nat.succ_le_succ z,(w.div.later_high w.left z).mpr v⟩

theorem at_clone : TailSafe B d i J r (a+1) := by
  have q := w.div
  have c := q.clone
  have f := w.first
  have g' := w.lt_a
  refine ⟨⟨?_,?_,?_⟩,w.through_clone (.inl rfl) (Nat.succ_le_succ (Nat.le_of_lt q.left))⟩
  · intro v _
    have e := v.only_parent c
    exact ⟨_,_,_,by rw [e];exact q.link,w.above e,.inl rfl⟩
  · intro k z b n
    have h := (q.same (Nat.lt_succ_self _)).mp ((q.earlier g').mp b)
    rcases Nat.eq_or_lt_of_le w.left with j|j
    · have g := w.prev.label.high (by rw [j];exact h : A k z d i)
      have a' := w.above j
      have p : r ≤ renew d i r := by
        have := le w.prev.label.bit
        unfold renew;split <;> omega
      subst i
      exact False.elim (n ((RowAt.down (.inr (root ((q.same (Nat.lt_succ_self _)).mpr h)))
        q.link (by omega))))
    have e' := w.prev.face.direct (w.holds.to_touch j) w.live_a h
    exact False.elim (n ((q.earlier j).mpr ((q.same (Nat.lt_succ_self _)).mpr e')))
  intro k j b u e
  have b' := (q.same w.start).mp b
  have y := lt e.bit
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with j'|j'
  · subst j
    obtain ⟨v,t⟩ := e.unique q.self_edge
    subst H;subst g
    have l : i < a := by
      rcases Nat.eq_or_lt_of_le w.left with h|h
      · have e' := w.above h
        have := w.prev.at_renew b'
        omega
      exact h
    have m : Edge A d i k d := by
      refine ⟨b',?_⟩
      intro K s v
      have r' := le v
      by_cases h : k < K
      · exact False.elim (w.static (high_iff_tall.mpr
          ⟨_,_,_,v,.inl h,w.holds⟩))
      omega
    refine ⟨fun h => False.elim (h (m.change q.same w.start)),?_⟩
    intro t
    obtain ⟨_,_,z,u⟩ := t.of_child q.valid c (.inl rfl)
    have := e.high z;omega
  have w' := w.holds.to_touch (Nat.lt_of_le_of_lt u j')
  have e' : Edge A j a k d := by
    have m : ∀ {k s}, B k s j (a+1) ↔ A k s j a :=
      (q.earlier j').trans (q.same (Nat.lt_succ_self _))
    exact ⟨m.mp e.bit,fun ⦃_ _⦄ v => e.high (m.mpr v)⟩
  have old := w.prev.old b' u w' e'
  constructor
  · intro n
    exact False.elim ((old.1 (fun z => n (z.change q.same w.start))).1.leaf (.inr w') w.live_a)
  intro y
  exact False.elim ((old.2 ((y.earlier q.valid j' (Nat.le_succ _)).change_prefix q.same.symm
    (Nat.lt_succ_self _))).1 w.live_a)
end FixedMark

end OneY.Normalization.Table
