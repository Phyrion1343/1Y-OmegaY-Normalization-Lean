import Launch

/-! # Persistence of returns under shifting -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

/-- A return remains a return after shifting if any intervening
components required at the anchor are present in the second column. -/
def Enough (X F : Table) (a L r i : Nat) :=
  r = a → ∀ ⦃k q⦄, X k q a (a+L) → F k q a i

theorem Slide.pair (s : Slide F X a L n) (l : a ≤ r) (z : r < j) (y : j < n)
    (f : Filled X a L) (e : Enough X F a L r j) (u : Match F r F j r) :
    Match X (r+L) X (j+L) (r+L) := by
  let g := Stretch.shift a L
  have wr : g r = r+L := push_right _ l
  have wj : g j = j+L := push_right _ (by omega : a ≤ j)
  intro k q i hi
  have t : g.dn i ≤ r := g.adj.mpr (by omega)
  rw [← wr,← wj]
  rcases Nat.eq_or_lt_of_le t with h|h
  · have b : r = a := by
      by_contra c
      have m := Stretch.shift_thin (show a < r by omega) L (i:=i) (by rw [wr];exact hi)
      exact Nat.ne_of_lt m h
    rw [b] at wr hi h e z ⊢
    have ia : a ≤ i := by
      by_contra c
      have p : g.dn i = i := pull_left L (Nat.le_of_lt (Nat.lt_of_not_le c))
      omega
    have m := s (k:=k) (q:=q) (i:=i) y (show g.dn i < j by omega)
    rw [m]
    rw [wr]
    constructor
    · intro v
      refine ⟨⟨?_,(shift_stop _ _ _ ia hi).mpr v⟩,?_⟩
      · rcases Nat.lt_or_ge q a with o|o
        · exact stop_outside _ _ _ (.inl o)
        exact (shift_stop _ _ _ o (Nat.lt_of_le_of_lt (le v) hi)).mpr (root v)
      change F k (pull a L q) (g.dn i) j
      rw [h];exact e rfl (f ia v)
    exact fun v => (shift_stop _ _ _ ia hi).mp v.1.2
  rw [s (Nat.lt_trans z y) h,s y (Nat.lt_trans h z),u h]

theorem Slice.lift_over {p : Peak F x K q y} (s : Slice p X Z Y a L)
    (o : Ordered F) (h : Over F r d j) (last : j+d = x) (l : a ≤ r)
    (e : Enough X F a L r (r+d)) : Over X (r+L) d (j+L) := by
  subst x
  have v := h.width
  have h' := h.start
  have z := s.cut
  obtain ⟨B,b,t,w,c⟩ := h.ordered_witness o
  obtain ⟨C,m⟩ := move_last (s.slide.congr w.symm) z
  have lost : Short C (j+d+L) X (j+d+L) (j+d+L) := by
    rcases p.floor w c b with u|u
    · have k := (w.trans p.down_same.symm).extend u
      have y' := slide_same (m.slide.congr k) s.floor z
        ((m.pre.trans s.start.symm).restrict (by omega))
      exact y'.symm.short s.above
    have q' := u.map m.slide s.floor
      (by rw [show (Stretch.shift a L).up (j+d) = j+d+L from push_right _ (Nat.le_of_lt z)]
          exact m.pre.trans s.start.symm) (Stretch.shift_thin z L)
    rw [show (Stretch.shift a L).up (j+d) = j+d+L from push_right _ (Nat.le_of_lt z)] at q'
    exact q'.trans s.above (m.pre.trans s.start.symm)
  refine ⟨v,Nat.add_lt_add_right h' L,C,?_,?_,?_⟩
  · let g := Stretch.shift a L
    have a' : Match F r F (r+d) r := by
      intro k q i u
      exact (shift_anchor h.prior h' u).symm
    have match' := s.slide.pair l (show r < r+d by omega) (by omega) s.filled e a'
    have first : Slide X C (r+L) d (r+L+1) := by
      apply initial_slide (m.pre.restrict (by omega))
      intro k q i u
      rw [show r+L+d = r+d+L by omega,m.pre (show r+d+L < j+d+L by omega)]
      exact (match' u).symm
    have t' : Packed F C ((Stretch.shift (r+L) d).comp g) (j+1) := by
      rw [← show g r = r+L from push_right _ l,commute_at ((Stretch.linear_shift a L).sub l)]
      exact t.comp m.slide (by
        intro i u
        change push _ _ _ < _
        unfold push;split <;> omega)
    have z' := (s.slide.restrict (by omega : j+1 ≤ j+d)).cancel_point t'
      ((Stretch.linear_shift a L).sub l) (Nat.le_of_lt h')
      (by rw [show (Stretch.shift a L).up r = r+L from push_right _ l];exact first)
    rwa [show (Stretch.shift a L).up j = j+L from push_right _ (by omega : a ≤ j)] at z'
  · rw [show j+L+d = j+d+L by omega];exact m.pre
  rwa [show j+L+d = j+d+L by omega]

theorem Plan.clean {gate : Gate A} (p : Plan gate)
    (u : Shortest A gate.a gate.m gate.last)
    (l : gate.a ≤ r) (e : Enough gate.X p.F gate.a gate.d r (r+d)) :
    ¬Over p.F r d j := by
  intro h
  have y := h.bound_end
  rw [p.slice.left] at y
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with z|z
  · have w := p.slice.lift_over p.ordered h z l e
    have eq : j+gate.d+d = gate.last := by unfold Gate.last;omega
    have v := w.change (by rw [eq];exact gate.start : Same A gate.X (j+gate.d+d+1))
    have b := u.least (show Excess A (r+gate.d) (r+gate.d+d) gate.last from
      ⟨d,j+gate.d,rfl,eq,v⟩)
    have := h.start
    have := gate.stop
    omega
  have v := h.change (p.prev.symm.restrict z)
  exact u.prior.block (by unfold Gate.last;omega) v

end OneY.Normalization.Table
