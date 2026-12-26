import ScalePassShift

/-!
Trees and edge strengths across an independent insertion.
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

theorem push_order : push m n i ≤ push m n j ↔ i ≤ j :=
  (pushMono _ _).le_iff_le
theorem push_less : push m n i < push m n j ↔ i < j :=
  (pushMono _ _).lt_iff_lt
theorem push_succ (h : m ≤ i) (n : Nat) : push m n (i+1) = push m n i+1 := by
  rw [push_right h,push_right (Nat.le_succ_of_le h)];omega

theorem push_renew (m n d i : Nat) (K : Addr) :
    renew (push m n d) (push m n i) (K.map (push m n)) =
      (renew d i K).map (push m n) := by
  cases K with
  | sky => rfl
  | tip P a e =>
    simp only [renew,Addr.map_tip,(pushMono m n).injective.eq_iff]
    split <;> rfl

theorem push_onto (n : Nat) (w : m ≤ i) (l : push m n i ≤ j) : ∃ b, j = push m n b :=
  ⟨pull m n j,(push_pull (by rw [push_right w] at l;omega : m+n ≤ j)).symm⟩
namespace Ins
variable (h : Ins A B m n)
include h
local notation "μ" => push m n
theorem project_bit (b : B k (μ i) (μ j)) : ∃ g, k = Addr.map (μ) g ∧ A g i j := by
  obtain ⟨g,t,rfl,e,u⟩ := h.old b
  obtain rfl := (pushMono _ _).injective e
  exact ⟨g,rfl,u⟩

theorem paths : Touch B (μ i) (μ t) ↔ Touch A i t := by
  constructor
  · rintro ⟨_,v⟩
    obtain ⟨_,_,g⟩ := h.project_bit v
    exact touch g
  rintro ⟨_,v⟩;exact touch (h.rel.mpr v)

theorem contains : Contains B (μ i) (μ t) ↔ Contains A i t := by
  unfold Contains;rw [(pushMono _ _).injective.eq_iff,h.paths]

theorem child : Child B (μ i) (μ t) ↔ Child A i t := by
  constructor
  · exact fun v => ⟨h.paths.mp v.path,fun l e => v.last (push_strict m n l) (h.paths.mpr e)⟩
  intro v
  refine ⟨h.paths.mpr v.path,?_⟩
  intro j l z
  obtain ⟨k,b⟩ := z
  obtain ⟨_,_,_,rfl,a⟩ := h.old b
  exact v.last (push_less.mp l) (touch a)

theorem match_iff : Match B (μ i) B (μ j) (μ t) ↔ Match A i A j t := by
  constructor
  · intro u k q l
    exact h.rel.symm.trans ((u (push_less.mpr l)).trans h.rel)
  intro w k q l
  constructor
  · intro u
    obtain ⟨_,_,rfl,rfl,b⟩ := h.old u
    exact h.rel.mpr ((w (push_less.mp l)).mp b)
  intro u
  obtain ⟨_,_,rfl,rfl,b⟩ := h.old u
  exact h.rel.mpr ((w (push_less.mp l)).mpr b)

theorem edge : Edge B (μ i) (μ t) (K.map (μ)) ↔ Edge A i t K := by
  constructor
  · intro v
    exact ⟨h.rel.mp v.bit,fun ⦃_⦄ b =>
      (shiftMono _ _).le_iff_le.mp (v.high (h.rel.mpr b))⟩
  intro v
  refine ⟨h.rel.mpr v.bit,?_⟩
  intro k b
  obtain ⟨q,rfl,g⟩ := h.project_bit b
  exact (shiftMono _ _).monotone (v.high g)

theorem peaks : Peak B (μ t) (K.map (μ)) (μ i) ↔ Peak A t K i := by
  constructor
  · intro v
    refine ⟨h.rel.mp v.bit,?_⟩
    intro k j b
    have g := v.high (h.rel.mpr b)
    exact ⟨(shiftMono _ _).le_iff_le.mp g.1,fun e => push_order.mp (g.2 (by rw [e]))⟩
  intro v
  refine ⟨h.rel.mpr v.bit,?_⟩
  intro k j b
  obtain ⟨g,r,rfl,rfl,z⟩ := h.old b
  have a' := v.high z
  exact ⟨(shiftMono _ _).monotone a'.1,fun e =>
    push_order.mpr (a'.2 ((shiftMono _ _).injective e))⟩

theorem tops : Top B (μ t) (K.map (μ)) ↔ Top A t K := by
  constructor
  · rintro ⟨_,b⟩
    obtain ⟨_,_,_,rfl,_⟩ := h.old b.bit
    exact ⟨_,h.peaks.mp b⟩
  rintro ⟨_,b⟩;exact ⟨_,h.peaks.mpr b⟩

theorem tall_at : TallAt B (μ i) (K.map (μ)) (μ t) ↔ TallAt A i K t := by
  constructor
  · rintro ⟨j,k,b,z,u⟩
    obtain ⟨r,rfl⟩ : ∃ r, j = μ r := by
      rcases u with v|⟨_,v⟩
      · exact ⟨_,v⟩
      exact ⟨_,(h.free.undo v).symm⟩
    obtain ⟨g,rfl,v⟩ := h.project_bit b
    exact ⟨_,_,v,(shiftMono _ _).lt_iff_lt.mp z,h.contains.mp u⟩
  rintro ⟨_,_,v,z,t⟩
  exact ⟨_,_,h.rel.mpr v,shiftMono _ _ z,h.contains.mpr t⟩

theorem static (e : K ≠ .sky) : Static B (μ i) (K.map (μ)) ↔ Static A i K := by
  unfold Static
  rw [Addr.deg_map,Addr.q_map e,h.tall_at]

theorem stops (l : m ≤ t) : LastIn B (μ i) (μ t) ↔ LastIn A i t := by
  unfold LastIn;rw [← push_succ l,h.paths]

theorem live_at (l : m ≤ t) : Live B (μ t) ↔ Live A t := by
  unfold Live;rw [← push_succ l,h.paths]

theorem end_at (l : m ≤ t) : EndAt B (μ i) (K.map (μ)) (μ t) ↔ EndAt A i K t := by
  unfold EndAt Tall
  rw [h.tall_at,← push_succ l]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨j,v,u⟩
    obtain ⟨b,rfl⟩ := push_onto n (Nat.le_succ_of_le l) v
    exact ⟨_,push_order.mp v,h.tall_at.mp u⟩
  rintro ⟨_,v,u⟩;exact ⟨_,push_order.mpr v,h.tall_at.mpr u⟩
end Ins

end Table

end OmegaY.Normalization.Scale
