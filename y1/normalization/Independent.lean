import PassShift

/-! # Trees and marks on either side of an independent insertion -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem push_order : push m n i ≤ push m n j ↔ i ≤ j :=
  ⟨fun l => Nat.le_of_not_lt (fun g => Nat.not_le_of_lt (push_strict m n g) l),
    push_mono m n⟩
theorem push_less : push m n i < push m n j ↔ i < j :=
  ⟨fun l => Nat.lt_of_not_ge (fun g => Nat.not_le_of_lt l (push_mono m n g)),
    push_strict m n⟩
theorem push_succ (h : m ≤ i) (n : Nat) : push m n (i+1) = push m n i+1 := by
  rw [push_right _ h,push_right _ (Nat.le_succ_of_le h)];omega

theorem push_renew (m n d i r : Nat) :
    renew (push m n d) (push m n i) (push m n r) = push m n (renew d i r) := by
  unfold renew;simp only [push_inj];split <;> rfl

theorem push_onto (n : Nat) (w : m ≤ i) (l : push m n i ≤ j) : ∃ b, j = push m n b :=
  ⟨pull m n j,(push_pull (by rw [push_right _ w] at l;omega : m+n ≤ j)).symm⟩

namespace Ins
variable (h : Ins A B m n)
include h
local notation "μ" => push m n

theorem project_bit (b : B k q i (μ j)) : A k (pull m n q) (pull m n i) j :=
  h.rel.mp (by rw [h.free.undo (root b),h.free.undo b];exact b)

theorem paths : Touch B (μ i) (μ t) ↔ Touch A i t := by
  constructor
  · rintro ⟨_,_,v⟩
    have u := h.project_bit v
    rw [pull_push] at u;exact touch u
  rintro ⟨_,_,v⟩;exact touch (h.rel.mpr v)

theorem contains : Contains B (μ i) (μ t) ↔ Contains A i t := by
  unfold Contains;rw [push_inj,h.paths]

theorem child : Child B (μ i) (μ t) ↔ Child A i t := by
  constructor
  · exact fun v => ⟨h.paths.mp v.path,
      fun l e => v.last (push_strict m n l) (h.paths.mpr e)⟩
  intro v
  refine ⟨h.paths.mpr v.path,?_⟩
  intro j l z
  obtain ⟨k,q,b⟩ := z
  have eq := h.free.undo b
  rw [← eq,push_less] at l
  exact v.last l (touch (h.project_bit b))

theorem edge : Edge B (μ i) (μ t) K (μ r) ↔ Edge A i t K r := by
  constructor
  · intro v
    exact ⟨h.rel.mp v.bit,fun ⦃_ _⦄ b =>
      (v.high (h.rel.mpr b)).imp_right (fun u => ⟨u.1,push_order.mp u.2⟩)⟩
  intro v
  refine ⟨h.rel.mpr v.bit,?_⟩
  intro k q b
  have g := h.project_bit b
  rw [pull_push] at g
  exact (v.high g).imp_right fun u => ⟨u.1,pull_le_iff.mp u.2⟩

theorem peaks : Peak B (μ t) K (μ r) (μ i) ↔ Peak A t K r i := by
  constructor
  · intro v
    refine ⟨h.rel.mp v.bit,?_⟩
    intro k q j b
    have g := v.high (h.rel.mpr b)
    exact ⟨g.1,fun e => push_order.mp (g.2.1 e),
      fun e u => push_order.mp (g.2.2 e ((push_inj m n).mpr u))⟩
  intro v
  refine ⟨h.rel.mpr v.bit,?_⟩
  intro k q j b
  have g := v.high (h.project_bit b)
  refine ⟨g.1,fun e => pull_le_iff.mp (g.2.1 e),?_⟩
  rintro e rfl
  exact pull_le_iff.mp (g.2.2 e (pull_push _ _ _))

theorem tops : Top B (μ t) K (μ r) ↔ Top A t K r := by
  constructor
  · rintro ⟨j,y⟩
    have := h.free.undo y.bit
    exact ⟨_,h.peaks.mp (by rw [this];exact y : Peak B (μ t) K (μ r) (μ (pull m n j)))⟩
  rintro ⟨_,v⟩;exact ⟨_,h.peaks.mpr v⟩

theorem tall_at : TallAt B (μ i) K (μ r) (μ t) ↔ TallAt A i K r t := by
  constructor
  · rintro ⟨b,k,q,v,e,u⟩
    have z : μ (pull m n b) = b := by
      rcases u with rfl|⟨_,_,b'⟩
      · rw [pull_push]
      exact h.free.undo b'
    rw [← z] at u v
    have w := h.project_bit v
    rw [pull_push] at w
    exact ⟨_,_,_,w,e.imp_right (fun f => ⟨f.1,(Stretch.shift m n).follows f.2⟩),
      h.contains.mp u⟩
  rintro ⟨_,_,_,b,w,v⟩
  exact ⟨_,_,_,h.rel.mpr b,w.imp_right (fun e => ⟨e.1,push_strict m n e.2⟩),
    h.contains.mpr v⟩

theorem static : Static B (μ i) K (μ r) ↔ Static A i K r := by
  unfold Static;rw [high_iff_tall,high_iff_tall,h.tall_at]

theorem stops (l : m ≤ t) : LastIn B (μ i) (μ t) ↔ LastIn A i t := by
  unfold LastIn;rw [← push_succ l,h.paths]

theorem live_at (l : m ≤ t) : Live B (μ t) ↔ Live A t := by
  unfold Live;rw [← push_succ l,h.paths]

theorem end_at (l : m ≤ t) : EndAt B (μ i) K (μ r) (μ t) ↔ EndAt A i K r t := by
  unfold EndAt Tall
  rw [h.tall_at,← push_succ l]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨j,v,u⟩
    obtain ⟨b,rfl⟩ := push_onto n (Nat.le_succ_of_le l) v
    exact ⟨_,push_order.mp v,h.tall_at.mp u⟩
  rintro ⟨_,v,u⟩;exact ⟨_,push_mono m n v,h.tall_at.mpr u⟩

end Ins
namespace Ins
variable (h : Ins A B m n)
include h
local notation "μ" => push m n

theorem pass (l : m ≤ i) (z : i ≤ t) :
    Passed B (μ i) K (μ q) (μ t) ↔ Passed A i K q t := by
  rw [push_right _ l,push_right _ (Nat.le_trans l z)]
  exact h.passed l

theorem mark_back (l : m ≤ i) (z : Mark B (μ d) (μ i) J (μ r)) : Mark A d i J r := by
  refine ⟨h.child.mp z.parent,h.edge.mp z.label,h.static.mp z.quiet,?_,?_,?_,?_⟩
  · intro b c v
    have u := z.grows (h.child.mpr c) ((h.live_at (Nat.le_trans l (Nat.le_of_lt c.path.lt))).mpr v)
    rw [push_renew] at u
    exact h.tall_at.mp u
  · intro t k q w b g
    have u := z.face (h.paths.mpr w) (h.rel.mpr b) (fun e => g (h.rel.mp e))
    refine ⟨(h.stops (Nat.le_trans l (Nat.le_of_lt w.lt))).mp u.1,?_⟩
    intro K p y e
    exact push_order.mp (u.2 (h.peaks.mpr e))
  · intro k j t b v w e
    have q := z.old (h.rel.mpr b) (push_mono m n v) (h.paths.mpr w) (h.edge.mpr e)
    have mt := Nat.le_trans l (Nat.le_of_lt w.lt)
    constructor
    · intro u
      obtain ⟨a,o⟩ := q.1 (fun v => u (h.edge.mp v))
      exact ⟨(h.stops mt).mp a,h.tops.mp o⟩
    intro f
    obtain ⟨a,o⟩ := q.2 (h.tall_at.mpr f)
    exact ⟨fun v => a ((h.live_at mt).mpr v),h.tops.mp o⟩
  intro k t b v w
  have t' := Nat.le_of_lt v.1.path.lt
  exact (h.pass l t').mp
    (z.shield (h.rel.mpr b) ((h.end_at (Nat.le_trans l t')).mpr v) (h.tops.mpr w))

theorem mark_forward (l : m ≤ i) (z : Mark A d i J r) : Mark B (μ d) (μ i) J (μ r) := by
  refine ⟨h.child.mpr z.parent,h.edge.mpr z.label,h.static.mpr z.quiet,?_,?_,?_,?_⟩
  · intro b c v
    obtain ⟨b,rfl⟩ := push_onto n l (Nat.le_of_lt c.path.lt)
    have c' := h.child.mp c
    rw [push_renew]
    exact h.tall_at.mpr (z.grows c' ((h.live_at (Nat.le_trans l (Nat.le_of_lt c'.path.lt))).mp v))
  · intro t k q w b g
    obtain ⟨t,rfl⟩ := push_onto n l (Nat.le_of_lt w.lt)
    obtain ⟨q,rfl⟩ : ∃ a, q = μ a := ⟨_,(h.free.undo (root b)).symm⟩
    have t' := h.paths.mp w
    have u := z.face t' (h.rel.mp b) (fun e => g (h.rel.mpr e))
    refine ⟨(h.stops (Nat.le_trans l (Nat.le_of_lt t'.lt))).mpr u.1,?_⟩
    intro K p y e
    obtain ⟨y,rfl⟩ : ∃ a, y = μ a := ⟨_,(h.free.undo e.bit).symm⟩
    obtain ⟨p,rfl⟩ : ∃ a, p = μ a := ⟨_,(h.free.undo (root e.bit)).symm⟩
    exact push_mono m n (u.2 (h.peaks.mp e))
  · intro k j t b v w e
    obtain ⟨j,rfl⟩ := push_onto n l v
    obtain ⟨t,rfl⟩ := push_onto n l (Nat.le_of_lt w.lt)
    have q := z.old (h.rel.mp b) (push_order.mp v) (h.paths.mp w) (h.edge.mp e)
    have mt := Nat.le_trans l (Nat.le_of_lt (h.paths.mp w).lt)
    constructor
    · intro u
      obtain ⟨a,o⟩ := q.1 (fun v => u (h.edge.mpr v))
      exact ⟨(h.stops mt).mpr a,h.tops.mpr o⟩
    intro f
    obtain ⟨a,o⟩ := q.2 (h.tall_at.mp f)
    exact ⟨fun v => a ((h.live_at mt).mp v),h.tops.mpr o⟩
  intro k t b v w
  obtain ⟨t,rfl⟩ := push_onto n l (Nat.le_of_lt v.1.path.lt)
  have t' := (Nat.le_of_lt (push_less.mp v.1.path.lt))
  exact (h.pass l t').mpr
    (z.shield (h.rel.mp b) ((h.end_at (Nat.le_trans l t')).mp v) (h.tops.mp w))

end Ins

end OneY.Normalization.Table
