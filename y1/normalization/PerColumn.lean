import SegmentTag

/-! # Checking mark conditions one descendant at a time -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

/-- Clauses two through four of a mark at an individual descendant. -/
structure AtDesc (A : Table) (d i J r t : Nat) : Prop where
  grows : Child A i t → Live A t → TallAt A i J (renew d i r) t
  face : ∀ ⦃k q⦄, A k q d t → ¬ A k q i t →
    LastIn A i t ∧ ∀ ⦃K r y⦄, Peak A t K r y → y ≤ d
  old : ∀ ⦃k j⦄, A k d d i → i ≤ j → Edge A j t k d →
    (¬Edge A d i k d → LastIn A i t ∧ Top A t k d) ∧
    (TallAt A j k d t → ¬Live A t ∧ Top A t k d)

/-- No appeal to a local return comparison is needed at this column. -/
def OffPeak (A : Table) (d i t : Nat) :=
  ∀ ⦃k⦄, A k d d i → EndAt A i k i t → ¬Top A t k i

def TailSafe (A : Table) (d i J r t : Nat) := AtDesc A d i J r t ∧ OffPeak A d i t

theorem Mark.atDesc (h : Mark A d i J r) (v : Touch A i t) : AtDesc A d i J r t :=
  ⟨fun c => h.grows c,fun ⦃_ _⦄ => h.face v,fun ⦃_ _⦄ g l => h.old g l v⟩

theorem Mark.combine (h : Mark A d i J r) (l : i < x)
    (s : Same B A x) (v : ∀ ⦃t⦄, Touch B i t → AtDesc B d i J r t)
    (q : Shields B d i) : Mark B d i J r := by
  refine ⟨h.parent.change s l,h.label.change s l,h.quiet.change s (Nat.lt_trans h.parent.path.lt l),
    fun ⦃_⦄ b => (v b.path).grows b,?_,?_,q⟩
  · intro t k q w g
    exact (v w).face g
  intro k j t a b c f
  exact (v c).old a b f

theorem Mark.off (h : Mark A d i J r) (w : Gate A) (l : i ≤ w.a) (u : w.last ≤ t)
    (z : w.Active) : OffPeak A d i t := by
  intro k b v g
  apply h.contradiction_at w l u b v _ g
  intro e
  subst i
  exact RowAt.down (.inl rfl) (h.seam z) (h.at_renew b)

namespace Ins
variable (h : Ins A B m n)
include h
local notation "μ" => push m n

theorem at_congr (l : m ≤ t) :
    AtDesc B (μ d) (μ i) J (μ r) (μ t) ↔ AtDesc A d i J r t := by
  constructor
  · intro v
    constructor
    · intro c b
      have u := v.grows (h.child.mpr c) ((h.live_at l).mpr b)
      rw [push_renew] at u;exact h.tall_at.mp u
    · intro k q b g
      obtain ⟨z,u⟩ := v.face (h.rel.mpr b) (fun e => g (h.rel.mp e))
      exact ⟨(h.stops l).mp z,fun ⦃_ _ _⦄ e => push_order.mp (u (h.peaks.mpr e))⟩
    intro k j b w e
    have q := v.old (h.rel.mpr b) (push_mono m n w) (h.edge.mpr e)
    rw [h.edge,h.stops l,h.tops,h.tall_at,h.live_at l] at q
    exact q
  intro v
  constructor
  · intro c b
    rw [push_renew,h.tall_at]
    exact v.grows (h.child.mp c) ((h.live_at l).mp b)
  · intro k q b g
    obtain ⟨q,rfl⟩ : ∃ a, q = μ a := ⟨_,(h.free.undo (root b)).symm⟩
    obtain ⟨z,u⟩ := v.face (h.rel.mp b) (fun e => g (h.rel.mpr e))
    refine ⟨(h.stops l).mpr z,?_⟩
    intro K p y e
    obtain ⟨y,rfl⟩ : ∃ a, y = μ a := ⟨_,(h.free.undo e.bit).symm⟩
    obtain ⟨p,rfl⟩ : ∃ a, p = μ a := ⟨_,(h.free.undo (root e.bit)).symm⟩
    exact push_mono _ _ (u (h.peaks.mp e))
  intro k j b w e
  obtain ⟨j,rfl⟩ : ∃ a, j = μ a := ⟨_,(h.free.undo e.bit).symm⟩
  rw [h.edge,h.stops l,h.tops,h.tall_at,h.live_at l]
  exact v.old (h.rel.mp b) (push_order.mp w) (h.edge.mp e)

theorem off_congr (l : m ≤ t) : OffPeak B (μ d) (μ i) (μ t) ↔ OffPeak A d i t := by
  constructor
  · intro v k b c p
    exact v (h.rel.mpr b) ((h.end_at l).mpr c) (h.tops.mpr p)
  intro v k b c p
  exact v (h.rel.mp b) ((h.end_at l).mp c) (h.tops.mp p)

theorem tail_congr (l : m ≤ t) (s : i < m) (v : d < i) (u : r ≤ d) :
    TailSafe B d i J r (μ t) ↔ TailSafe A d i J r t := by
  have z := and_congr (h.at_congr (d:=d) (i:=i) (J:=J) (r:=r) l)
    (h.off_congr (d:=d) (i:=i) l)
  rw [push_left n s,push_left n (by omega : d < m),push_left n (by omega : r < m)] at z
  exact z
end Ins

end OneY.Normalization.Table
