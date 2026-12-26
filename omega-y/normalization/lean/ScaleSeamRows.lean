import ScaleMarked

/-!
The controlling column and the strength of every actual split.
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
namespace Gate
variable (w : Gate A)
theorem start_anchor : w.a < w.anchor := Nat.lt_add_of_pos_right w.offset
theorem current : w.x < w.last := Nat.lt_add_of_pos_right w.offset
theorem controlling : w.m < w.last := Nat.lt_of_le_of_lt w.border w.axis

theorem seam (l : i ≤ w.a) :
    A k i w.anchor ↔ w.root.down k i w.m :=
  (w.start (Nat.lt_succ_of_lt w.axis)).trans (w.clash.seam l)

theorem back (l : i ≤ w.a) :
    A k i w.anchor ↔ A k i w.m :=
  (w.seam l).trans ((w.start (Nat.lt_succ_of_lt w.controlling)).trans
    (w.clash.front (Nat.lt_succ_self _))).symm

theorem peer (l : i < w.a) :
    A k i w.anchor ↔ A k i w.a :=
  ((w.seam (Nat.le_of_lt l)).trans (w.root.left_iff l)).trans
    (w.prior w.root.left).symm

theorem row : Loc A w.a w.H :=
  (w.prior.loc w.root.left).mpr (loc w.root.bit)

theorem anchor_bound (h : A k w.a w.anchor) : k < w.H :=
  (w.root.edge_iff.mp ((w.seam le_rfl).mp h)).2

theorem predecessor (b : Loc A w.a k) (g : k < w.H) :
    A k w.a w.anchor :=
  (w.seam le_rfl).mpr (w.root.edge_iff.mpr ⟨(w.prior.loc w.root.left).mp b,g⟩)

theorem not_here : ¬ A w.H w.a w.anchor :=
  fun b => lt_irrefl _ (w.anchor_bound b)

theorem controller (c : Child A w.a b) (l : b < w.m) :
    A w.H w.a b :=
  (w.prior l).mpr ((c.change w.prior.symm l).height w.generator
    (Nat.le_of_lt l) w.root.bit)

theorem pressing (h : w.Active) : Touch A w.a w.anchor :=
  (w.clash.root h).change w.start (Nat.lt_succ_of_lt w.axis)

theorem final (h : w.Active) : Touch A w.anchor w.last :=
  (w.clash.last_path h).change w.start (Nat.lt_succ_self _)
end Gate

variable {w : Gate A} {p' : Plan w}

theorem Mark.seam (h : Mark A d w.a J) (v : w.Active) :
    A (renew d w.a J) w.a w.anchor := by
  have b := (w.peer h.parent.path.lt).mpr h.label.bit
  have l := (w.final v).live w.valid
  rcases h.label.le.eq_or_lt with e|e
  · cases J with
    | sky => exact (pos b rfl).elim
    | tip P r k =>
      obtain rfl : r = d := e
      obtain rfl : k = 0 := h.proper rfl
      rw [renew_self]
      exact h.request w.valid (w.pressing v) l b
  rw [renew_left e]
  exact h.face.direct (w.pressing v) l b

theorem Mark.below (h : Mark A d w.a J) (v : w.Active) :
    renew d w.a J < w.H := w.anchor_bound (h.seam v)

theorem Plan.throughA (p : Plan w) : Contains A p.b w.anchor :=
  p.through.change w.start (Nat.lt_succ_of_lt w.axis)

theorem Plan.throughX (p : Plan w) : Touch A w.a w.last :=
  (w.pressing p.active).trans (w.final p.active)

theorem Plan.b_le (p : Plan w) : p.b ≤ p.cutAt := by
  rcases p.cutting with ⟨_,t⟩|⟨_,t⟩ <;> have := p.hit.lt <;> omega

theorem lip_zero (v : Loc A a K) (p : K.lip a ≠ .sky) (l : (K.lip a).deg = 0) : K.lip a = K := by
  rcases Addr.lip_cases (a:=a) (h:=K) with y|⟨P,r,rfl,e⟩
  · exact y
  rw [e] at l
  rw [e] at p
  exact (Addr.not_permits_of_zero l p v.valid.2.2).elim

theorem Plan.Pick.static (h : p'.Pick c L) : Static A c L := by
  have b := h.location
  cases h with
  | low => exact Static.self _ _ rfl
  | inherited => exact Static.self _ _ rfl
  | direct _ u v =>
    intro g
    have e := lip_zero w.row b.pos g
    rw [e] at g ⊢
    intro f
    obtain ⟨j,z,b⟩ := p'.tall_used v
    exact u ⟨g,f.above,_,z,f.trans (.inr (touch b)),b⟩

theorem Plan.Pick.proper (h : p'.Pick c L) : Admissible c L := by
  cases h with
  | low e => exact fun _ => (Plan.Extra.low p' e).2.1
  | inherited _ v => exact fun _ => v.1
  | direct =>
    intro t
    rcases Addr.lip_cases (a:=w.a) (h:=w.H) with e|⟨P,k,e,r⟩
    · rw [e] at t ⊢
      exact Nat.eq_zero_of_not_pos fun z => (Addr.lip_pos t w.row.pos z).ne e.symm
    rw [r] at t
    have v := w.row
    rw [e] at v
    rcases v.prefix with y|y
    · rw [r,y];rfl
    exact (t.not_lt (lt y)).elim

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.Pick.static
