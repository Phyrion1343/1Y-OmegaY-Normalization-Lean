import ScaleFixedMark

/-!
Verification at the new clone and the face clause past it.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1
namespace FixedMark
variable (w : FixedMark A B d i J a H x)
include w
theorem at_clone : TailSafe B d i J (a+1) := by
  have q := w.div
  have c := q.clone
  have f := w.first
  have g' := w.lt_a
  refine ⟨⟨?_,?_,?_⟩,w.through_clone (.inl rfl) (Nat.succ_le_succ (Nat.le_of_lt q.left))⟩
  · intro v _
    have e := v.only_parent c
    exact ⟨_,_,by rw [e];exact q.link,w.above e,.inl rfl⟩
  · intro k b n
    have h := (q.same (Nat.lt_succ_self _)).mp ((q.earlier g').mp b)
    rcases w.left.eq_or_lt with j|j
    · have v := w.link_bound (by rw [j];exact h : A k d i) j
      rw [j] at n
      exact (n v).elim
    have e' := w.prev.face.direct (w.holds.to_touch j) w.live_a h
    exact False.elim (n ((q.earlier j).mpr ((q.same (Nat.lt_succ_self _)).mpr e')))
  intro P j k b u e s t
  have b' := (q.same w.start).mp b
  have y := lt e.bit
  rcases (Nat.le_of_lt_succ y).eq_or_lt with j'|j'
  · subst j
    have r := e.unique q.self_edge
    subst k
    have m := s.eq_of_not_lt (fun h => w.avoids b' h t)
    subst H
    exact ⟨rfl,fun z => (z ((w.equality b' rfl).change q.same w.start)).elim,
      fun z => (q.no_high ⟨_,le_rfl,z⟩).elim⟩
  have w' := w.holds.to_touch (Nat.lt_of_le_of_lt u j')
  have e' : Edge A j a k := by
    have m : ∀ {k}, B k j (a+1) ↔ A k j a :=
      (q.earlier j').trans (q.same (Nat.lt_succ_self _))
    exact ⟨m.mp e.bit,fun ⦃_⦄ v => e.high (m.mpr v)⟩
  have old := w.prev.old b' u w' e' s t
  refine ⟨old.1,?_,?_⟩
  · intro n
    exact False.elim ((old.2.1 (fun z => n (z.change q.same w.start))).1.leaf (.inr w') w.live_a)
  intro y
  exact False.elim ((old.2.2 ((y.earlier q.valid j' (Nat.le_succ _)).same q.same.symm
    (Nat.lt_succ_self _))).1 w.live_a)

theorem left_face (l : a < t) (u : t ≤ x) (b : B k d (t+1)) (n : ¬B k i (t+1)) :
    LastIn B i (t+1) ∧ ∀ ⦃L z⦄, Peak B (t+1) L z → z ≤ d := by
  have z := w.lt_a
  have e : A k d t := by
    rcases w.div.prefix_old l u z b with h|⟨_,h,p,q⟩
    · exact h
    apply False.elim
    apply n
    rcases w.left.eq_or_lt with j|j
    · rw [j];exact p
    exact q j (w.prev.face.direct (w.holds.to_touch j) w.live_a h)
  have g : ¬A k i t := by
    intro h
    apply n
    rcases w.left.eq_or_lt with h'|h'
    · have s := w.link_bound (w.prev.parent.height w.ord (w.left.trans l.le) e) h'
      rw [h'] at h ⊢
      exact w.div.middle_send l u s h
    exact w.div.prefix_send l u h' h
  obtain ⟨a',v⟩ := w.prev.face (w.past l u) e g
  refine ⟨w.early_last l u a',?_⟩
  intro K j h
  obtain ⟨_,_,p⟩ := (touch e).peak
  have le' := v p
  obtain ⟨_,_,s,b'⟩ := w.div.give_top l u p
  have eq := (h.unique s).2
  rcases b' with ⟨t',_⟩|⟨_,_,_⟩
  · rw [push_left (Nat.lt_of_le_of_lt le' z)] at t';omega
  omega
end FixedMark

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.FixedMark.at_clone
