import ScaleBranchLow

/-!
A self-root threshold below the renewed strength either is a marked zero degree or lies strictly in a previous gap. In the latter case lifting its last root leaves it in the same gap.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Mark.back_zero (h : Mark A d i J) (b : Loc A i (P.tip i 0)) (z : P.size ≤ d)
    (e : P.tip i 0 ≤ renew d i J) : A (P.tip d 0) d i := by
  have u : Loc A d (P.tip d 0) := by
    rcases b.prefix with rfl|v
    · exact Loc.head _ _ _
    have l : P.q < d := by rw [Addr.size_eq (pos v)] at z;exact z
    exact Loc.after ((h.same l).mpr v) b.valid.2.2
  apply lower h.label.bit u
  rw [renew_map (valid h.label.bit) h.label.le h.parent.path.lt.le] at e
  apply (shiftMono d (i-d)).le_iff_le.mp
  rwa [Addr.map_tip,map_left b.valid.1 z,push_at,Nat.add_sub_of_le h.parent.path.lt.le]

theorem Mark.test (h : Mark A d i J) (v : Loc A i K)
    (q : K.q = i) (z : K.deg = 0) (e : K ≤ renew d i J) :
    ∃ P : Addr, A (P.tip d 0) d i ∧ P.tip d 0 < K ∧ K ≤ P.tip i 0 ∧
      (K = P.tip i 0 ∨ ∀ ⦃a n⦄, i ≤ a → K.map (push a n) < P.tip i 0) := by
  cases K with
  | sky => exact (v.pos rfl).elim
  | tip P s g =>
    change s = i at q
    subst s
    obtain rfl : g = 0 := z
    by_cases y : P.size ≤ d
    · exact ⟨P,h.back_zero v y e,Addr.tip_left _ h.parent.path.lt _ _,le_rfl,.inl rfl⟩
    have b := v.prefix.resolve_left (by rintro rfl;exact y (Nat.zero_le _))
    have w : P.q = d := by
      rw [Addr.size_eq (pos b)] at y
      exact le_antisymm (le_of_not_gt fun u => h.parent.last u (touch b)) (by omega)
    cases P with
    | sky => exact (pos b rfl).elim
    | tip Q r k =>
      change r = d at w
      subst r
      have t : 0 < k := v.valid.2.2
      have l := h.parent.path.lt
      have lt' := Addr.tip_left Q l k 0
      have old : Loc A d (Q.tip d 0) :=
        (loc b).raise_zero (Agree.refl _ _)
      refine ⟨Q,lower b old (Addr.tip_mono _ _ t.le),?_,
        ((Addr.tip_lt _ _ _).trans lt').le,.inr ?_⟩
      · exact Addr.lt_tip old.valid l (Addr.tip_right Q d t) 0
      intro a n f
      rw [Addr.map_tip,map_left (valid b) (l.trans_le f : d < a)]
      exact (Addr.tip_lt _ _ _).trans lt'

theorem Loc_pred (b : A (P.tip d 0) d i) (v : Loc A j K)
    (q : K.q = i) (t : P.tip d 0 < K) : Loc A j (P.tip d 0) := by
  have s := Loc.of_bit b
  rcases (q.symm.trans_le v.root).eq_or_lt with rfl | l
  · exact s
  exact s.move (show A K i j by rw [← q]; exact v.source (q.trans_lt l)) t.le

end Table

end OmegaY.Normalization.Scale
