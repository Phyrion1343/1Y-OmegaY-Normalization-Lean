import Marked
import Rewrite

/-! # The controller, its predecessor and the selected split row -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace Gate
variable (w : Gate A)
theorem start_anchor : w.a < w.anchor := Nat.lt_add_of_pos_right w.offset
theorem current : w.x < w.last := Nat.lt_add_of_pos_right w.offset
theorem controlling : w.m < w.last := Nat.lt_of_le_of_lt w.border w.axis

theorem seam (l : i ≤ w.a) :
    A k q i w.anchor ↔ w.root.down k q i w.m :=
  (w.start (Nat.lt_succ_of_lt w.axis)).trans (w.clash.seam l)

theorem back (l : i ≤ w.a) :
    A k q i w.anchor ↔ A k q i w.m :=
  (w.seam l).trans ((w.start (Nat.lt_succ_of_lt w.controlling)).trans
    (w.clash.front (Nat.lt_succ_self _))).symm

theorem peer (l : i < w.a) :
    A k q i w.anchor ↔ A k q i w.a :=
  ((w.seam (Nat.le_of_lt l)).trans (w.root.left_iff l)).trans
    (w.prior w.root.left).symm

theorem row : RowAt A w.a w.H w.g :=
  (at_row w.root.bit).change w.prior w.root.left

theorem anchor_bound (h : A k q w.a w.anchor) :
    k < w.H ∨ k = w.H ∧ q < w.g :=
  w.root.right_low (Nat.le_refl _) ((w.seam (Nat.le_refl _)).mp h)

theorem predecessor (b : RowAt A w.a k q) (g : k < w.H ∨ k = w.H ∧ q < w.g) :
    A k q w.a w.anchor := by
  rw [w.seam (Nat.le_refl _),w.root.right_iff (Nat.le_refl _)]
  exact ⟨(b.change w.prior.symm w.root.left).down w.root.bit (by omega),by omega⟩

theorem not_here : ¬ A w.H w.g w.a w.anchor :=
  fun b => by have := w.anchor_bound b;omega

theorem controller (c : Child A w.a b) (l : b < w.m) :
    A w.H w.g w.a b :=
  (w.prior l).mpr ((c.change w.prior.symm l).height w.generator
    (Nat.le_of_lt l) w.root.bit)

theorem pressing (h : w.Active) : Touch A w.a w.anchor :=
  (w.clash.root h).change w.start (Nat.lt_succ_of_lt w.axis)

theorem final (h : w.Active) : Touch A w.anchor w.last :=
  (w.clash.last_path h).change w.start (Nat.lt_succ_self _)
end Gate

variable {w : Gate A} {p' : Plan w}

theorem Mark.seam (h : Mark A d w.a J r) (v : w.Active) :
    A J (renew d w.a r) w.a w.anchor := by
  have b := (w.peer h.parent.path.lt).mpr h.label.bit
  have l := (w.final v).live w.valid
  unfold renew
  split
  · next e =>
      subst r
      exact h.request w.valid (w.pressing v) l b
  exact h.face.direct (w.pressing v) l b

theorem Mark.below (h : Mark A d w.a J r) (v : w.Active) :
    J < w.H ∨ J = w.H ∧ renew d w.a r < w.g :=
  w.anchor_bound (h.seam v)

theorem Plan.throughA (p : Plan w) : Contains A p.b w.anchor :=
  p.through.change w.start (Nat.lt_succ_of_lt w.axis)

theorem Plan.throughX (p : Plan w) : Touch A w.a w.last :=
  (w.pressing p.active).trans (w.final p.active)

theorem Plan.b_le (p : Plan w) : p.b ≤ p.cutAt := by
  rcases p.cutting with ⟨_,t⟩|⟨_,t⟩ <;> have := p.hit.lt <;> omega

theorem Plan.Pick.static (h : p'.Pick c L s) : Static A c L s := by
  cases h with
  | low => exact Static.self _ _ _
  | inherited => exact Static.self _ _ _
  | direct _ u v =>
    intro f
    have l := f.above
    have g : Uses A p'.cutAt w.a w.H w.g := p'.tall_used v
    obtain ⟨j,z,b⟩ := g
    exact u ⟨l,_,z,f.trans (touch b),b⟩

theorem Plan.Pick.at_row (h : p'.Pick c L s) : RowAt A c L s := by
  cases h with
  | low => exact .inl rfl
  | inherited => exact .inl rfl
  | direct => exact w.row

end OneY.Normalization.Table
