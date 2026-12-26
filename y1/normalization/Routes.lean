import Independent

/-! # Bottom paths and highest incident rows of moved columns -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace Slide
variable (h : Slide A B a L n)
include h
local notation "μ" => push a L

theorem at_image (u : j < n) (v : B k q (μ i) (μ j)) :
    A k (pull a L q) i j := by
  have l := push_less.mp (lt v)
  have z := h.under v u (by change pull a L (μ i) < j;rw [pull_push];exact l)
  change A k (pull a L q) (pull a L (μ i)) j at z
  rwa [pull_push] at z

theorem path (u : j < n) : Touch B (μ i) (μ j) ↔ Touch A i j := by
  constructor
  · rintro ⟨_,_,v⟩;exact touch (h.at_image u v)
  rintro ⟨_,_,b⟩;exact touch ((shift_image h u).mpr b)

theorem path' (u : j < n) : Contains B (μ i) (μ j) ↔ Contains A i j := by
  unfold Contains;rw [push_inj,h.path u]

theorem child (l : a ≤ i) (u : j < n) : Child B (μ i) (μ j) ↔ Child A i j := by
  constructor
  · intro v
    exact ⟨(h.path u).mp v.path,fun t e => v.last (push_strict _ _ t) ((h.path u).mpr e)⟩
  intro v
  refine ⟨(h.path u).mpr v.path,?_⟩
  intro t z c
  obtain ⟨b,rfl⟩ := push_onto L l (Nat.le_of_lt z)
  exact v.last (push_less.mp z) ((h.path u).mp c)

theorem edge (u : j < n) : Edge B (μ i) (μ j) K (μ r) ↔ Edge A i j K r := by
  constructor
  · intro v
    exact ⟨(shift_image h u).mp v.bit,fun ⦃_ _⦄ b =>
      (v.high ((shift_image h u).mpr b)).imp_right (fun z => ⟨z.1,push_order.mp z.2⟩)⟩
  intro v
  exact ⟨(shift_image h u).mpr v.bit,fun ⦃_ _⦄ b =>
    (v.high (h.at_image u b)).imp_right (fun z => ⟨z.1,pull_le_iff.mp z.2⟩)⟩

theorem tall (l : a ≤ i) (u : j < n) :
    TallAt B (μ i) K (μ r) (μ j) ↔ TallAt A i K r j := by
  constructor
  · rintro ⟨b,k,q,v,e,t⟩
    obtain ⟨b,rfl⟩ := push_onto L l (Nat.le_of_lt (lt v))
    have w := (h.path' u).mp t
    exact ⟨_,_,_,h.at_image (Nat.lt_of_le_of_lt w.le u) v,
      e.imp_right (fun f => ⟨f.1,(Stretch.shift a L).follows f.2⟩),w⟩
  rintro ⟨_,_,_,v,e,t⟩
  exact ⟨_,_,_,(shift_image h (Nat.lt_of_le_of_lt t.le u)).mpr v,
    e.imp_right (fun z => ⟨z.1,push_strict _ _ z.2⟩),(h.path' u).mpr t⟩

theorem static (l : a ≤ i) (u : i < n) (o : Ordered B) (s : Same B A (a+1))
    (c : Contains A a i) : Static B (μ i) K (μ r) ↔ Static A i K r := by
  unfold Static
  apply not_congr
  rcases Nat.lt_or_ge r a with t|t
  · rw [push_left _ t]
    exact ⟨fun v => (high_iff_tall.mpr ((high_iff_tall.mp v).earlier o t
      (by rw [push_right _ l];omega : a ≤ μ i))).same s.symm (Nat.lt_succ_self _) |>
        fun e => high_iff_tall.mpr ((high_iff_tall.mp e).trans c),by
      rintro ⟨b,q,v,e⟩
      have e' : Contains A b i := e
      have y := (shift_image h (Nat.lt_of_le_of_lt e'.le u)).mpr v
      rw [push_left _ t] at y
      exact ⟨_,_,y,(h.path' u).mpr e'⟩⟩
  rw [high_iff_tall,high_iff_tall]
  exact h.tall t u
end Slide

end OneY.Normalization.Table
