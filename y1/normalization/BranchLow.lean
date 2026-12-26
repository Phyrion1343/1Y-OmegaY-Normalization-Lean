import SeamRows

/-! # Direct children at the last anchor -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

variable {w : Gate A}

theorem AtMost.child (v : AtMost X Y t) (s : Same X Y t) (c : Child Y i t)
    (l : i ≤ j) (b : X k q j t) : Y k q j t := by
  by_contra z
  obtain ⟨_,_,_,y,h,_⟩ := v.more s b z
  exact c.last (Nat.lt_of_le_of_lt l y) (touch h)

/-- Even in the first unequal column, the strength of the direct
child above the anchor covers the incoming link. -/
theorem Plan.from_anchor (p : Plan w) (c : Child A w.anchor b) (z : b ≤ w.last)
    (v : A K q w.a w.anchor) : A K (push w.a w.d q) w.anchor b := by
  have L := c.path.lt
  have match' : ∀ {k q j}, w.anchor ≤ j → w.Z k q j b → A k q j b := by
    intro k q j l h
    apply (w.start (Nat.lt_succ_of_le z)).mpr
    rcases Nat.eq_or_lt_of_le z with e|e
    · subst b
      exact AtMost.child (.inr w.clash.lost) w.clash.prior
        (c.change w.start.symm (Nat.lt_succ_self _)) l h
    exact (w.clash.prior e).mp h
  have y : w.a < b-w.d := by unfold Gate.anchor at L;omega
  have u : b-w.d ≤ w.x := by unfold Gate.last at z;omega
  have g : push w.a w.d (b-w.d) = b := by rw [push_right _ (Nat.le_of_lt y)];omega
  have lift : ∀ {k q j}, w.a ≤ j → w.X k q j (b-w.d) →
      A k (push w.a w.d q) (j+w.d) b := by
    intro k q j l h
    have v' := (shift_image w.clash.repeated (Nat.lt_succ_of_le u)).mpr h
    rw [g,push_right _ l] at v'
    exact match' (Nat.add_le_add_right l _) v'
  have c' : Child w.X w.a (b-w.d) := by
    constructor
    · exact w.clash.ordered.interval (w.clash.old p.active) y u
    intro j l e
    obtain ⟨_,_,f⟩ := e
    exact c.last (Nat.add_lt_add_right l _) (touch (lift (Nat.le_of_lt l) f))
  have t' := c'.height w.clash.ordered (Nat.le_trans u (Nat.le_trans w.stop w.border))
    ((w.start (Nat.lt_succ_of_lt w.axis)).mp v)
  exact lift (Nat.le_refl _) t'

theorem Slice.low_at {p : Peak F x K r y} (h : Slice p X Z Y a d)
    (g : y = a) (b : X K r a (a+d)) : X K r a (x+d) := by
  subst y;exact h.low_hit b

theorem Plan.Low.left_bit {p : Plan w} (l : p.Low) : A p.K p.r w.a w.last :=
  (w.start (Nat.lt_succ_self _)).mpr (p.slice.low_at l.1 l.2)

theorem Plan.Low.link {p : Plan w} (l : p.Low) : A p.K p.r w.a w.anchor :=
  (w.start (Nat.lt_succ_of_lt w.axis)).mpr l.2

theorem Plan.Low.lower {p : Plan w} (l : p.Low) (b : A p.K d d p.r) :
    A p.K d w.anchor w.last := by
  have r := le l.2
  have x := w.cut
  have u := lt b
  have v : p.F p.K d d p.r := (p.prev (by omega)).mpr b
  have y : p.top.down p.K d p.y w.x :=
    (p.top.right_iff (Nat.le_refl _)).mpr ⟨refine p.top.bit v,by omega⟩
  have e := p.slice.image (Nat.le_refl _) y
  change w.X p.K (push w.a w.d d) (push w.a w.d p.y) w.last at e
  rw [l.1,push_base,push_left _ (by omega : d < w.a)] at e
  exact (w.start (Nat.lt_succ_self _)).mpr e

end OneY.Normalization.Table
