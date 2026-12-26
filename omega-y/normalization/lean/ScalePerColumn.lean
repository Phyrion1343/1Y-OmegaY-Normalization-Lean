import ScaleSegmentTag

/-!
Per-column mark conditions commute with excision through the full address map.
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

/-- The clauses at a single descendant, including the complete forbidden interval. -/
structure AtDesc (A : Table) (d i : Nat) (J : Addr) (t : Nat) : Prop where
  grows : Child A i t → Live A t → TallAt A i (renew d i J) t
  face : ∀ ⦃k⦄, A k d t → ¬ A k i t →
    LastIn A i t ∧ ∀ ⦃K y⦄, Peak A t K y → y ≤ d
  old : ∀ ⦃P j k⦄, A (Addr.tip P d 0) d i → i ≤ j → Edge A j t k →
    Addr.tip P d 0 ≤ k → k < Addr.tip P i 0 →
    k = Addr.tip P d 0 ∧
    (¬Edge A d i (Addr.tip P d 0) → LastIn A i t ∧ Top A t (Addr.tip P d 0)) ∧
    (TallAt A j (Addr.tip P d 0) t → ¬Live A t ∧ Top A t (Addr.tip P d 0))

def OffPeak (A : Table) (d i t : Nat) :=
  ∀ ⦃P⦄, A (Addr.tip P d 0) d i → EndAt A i (Addr.tip P i 0) t → ¬Top A t (Addr.tip P i 0)

def TailSafe (A : Table) (d i : Nat) (J : Addr) (t : Nat) :=
  AtDesc A d i J t ∧ OffPeak A d i t

theorem Mark.atDesc (h : Mark A d i J) (v : Touch A i t) : AtDesc A d i J t :=
  ⟨fun c => h.grows c,fun ⦃_⦄ => h.face v,fun ⦃_ _ _⦄ g l => h.old g l v⟩

theorem Mark.combine (h : Mark A d i J) (l : i < x)
    (s : Same B A x) (v : ∀ ⦃t⦄, Touch B i t → AtDesc B d i J t)
    (q : Shields B d i) : Mark B d i J := by
  have t := h.parent.path.lt.trans l
  refine ⟨h.parent.change s l,(s.match_col t _).trans (h.same.trans (s.symm.match_col l _)),
    h.label.change s l,h.quiet.change s t,h.proper,
    fun ⦃_⦄ b => (v b.path).grows b,?_,?_,q⟩
  · intro k t w g
    exact (v w).face g
  intro P j t k a b c f
  exact (v c).old a b f

theorem Mark.off (h : Mark A d i J) (w : Gate A) (l : i ≤ w.a) (u : w.last ≤ t)
    (z : w.Active) : OffPeak A d i t := by
  intro P b v g
  apply h.contradiction_at w l u b v _ g
  intro e
  subst i
  exact lower (h.seam z) (h.zero b) (h.at_renew b)
namespace Ins
variable (h : Ins A B m n)
include h
local notation "μ" => push m n
theorem at_congr (l : m ≤ t) :
    AtDesc B (μ d) (μ i) (J.map (μ)) (μ t) ↔ AtDesc A d i J t := by
  constructor
  · intro v
    constructor
    · intro c b
      have u := v.grows (h.child.mpr c) ((h.live_at l).mpr b)
      rw [push_renew] at u;exact h.tall_at.mp u
    · intro k b g
      obtain ⟨z,u⟩ := v.face (h.rel.mpr b) (fun e => g (h.rel.mp e))
      exact ⟨(h.stops l).mp z,fun ⦃_ _⦄ e => push_order.mp (u (h.peaks.mpr e))⟩
    intro P j k b w e y z
    have q := v.old (P:=P.map (μ)) (h.rel.mpr b) (push_order.mpr w) (h.edge.mpr e)
      ((shiftMono _ _).monotone y) (shiftMono _ _ z)
    rw [← Addr.map_tip,(shiftMono _ _).injective.eq_iff,h.edge,h.stops l,h.tops,h.tall_at,h.live_at l] at q
    exact q
  intro v
  constructor
  · intro c b
    rw [push_renew,h.tall_at]
    exact v.grows (h.child.mp c) ((h.live_at l).mp b)
  · intro k b g
    obtain ⟨q,rfl,b'⟩ := h.project_bit b
    obtain ⟨z,u⟩ := v.face b' (fun e => g (h.rel.mpr e))
    refine ⟨(h.stops l).mpr z,?_⟩
    intro K y e
    obtain ⟨_,_,rfl,rfl,_⟩ := h.old e.bit
    exact push_order.mpr (u (h.peaks.mp e))
  intro P j k b w e y z
  obtain ⟨Q,rfl⟩ := h.old_tip b
  obtain ⟨_,_,rfl,rfl,_⟩ := h.old e.bit
  rw [← Addr.map_tip,(shiftMono _ _).injective.eq_iff,h.edge,h.stops l,h.tops,h.tall_at,h.live_at l]
  exact v.old (P:=Q) (h.rel.mp b) (push_order.mp w) (h.edge.mp e)
      ((shiftMono _ _).le_iff_le.mp y) ((shiftMono _ _).lt_iff_lt.mp z)

theorem off_congr (l : m ≤ t) : OffPeak B (μ d) (μ i) (μ t) ↔ OffPeak A d i t := by
  constructor
  · intro v P b c p
    exact v (P:=P.map (μ)) (h.rel.mpr b) ((h.end_at l).mpr c) (h.tops.mpr p)
  intro v P b c p
  obtain ⟨Q,rfl⟩ := h.old_tip b
  exact v (P:=Q) (h.rel.mp b) ((h.end_at l).mp c) (h.tops.mp p)

theorem tail_congr (l : m ≤ t) (s : i < m) (v : d < i) (u : A J d i) :
    TailSafe B d i J (μ t) ↔ TailSafe A d i J t := by
  have z := and_congr (h.at_congr (d:=d) (i:=i) (J:=J) l)
    (h.off_congr (d:=d) (i:=i) l)
  rw [push_left s,push_left (v.trans s),map_left (valid u) ((Table.size u).trans (v.trans s))] at z
  exact z
end Ins

end Table

end OmegaY.Normalization.Scale
