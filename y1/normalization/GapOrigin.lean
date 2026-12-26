import Mixed

/-! # Identifying the source of a reference introduced by a copy -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {S T V B : Table} {x K g y i j k q r m d e a : Nat}

/-- The only group split in this move is the group of y. All other
extra columns are in an independent insertion. -/
theorem copied_gap {p : Peak S x K g y} (v : Virtual p V) (a : Ins V T m d)
    (t : T k q i ((twice y (x-y) m d).up r))
    (u : (twice y (x-y) m d).dn i = r) :
    r = y ∧ p.down k ((twice y (x-y) m d).dn q) y x := by
  let h := Stretch.shift y (x-y)
  change T k q i (push m d (h r)) at t
  have z : V k (pull m d q) (pull m d i) (h r) := by
    rw [← a.rel,a.free.undo t,a.free.undo (root t)]
    exact t
  have j := lt z
  change h.dn (pull m d i) = r at u
  have e : r = y := by
    rcases Nat.lt_trichotomy y r with b|b|b
    · exact False.elim (Nat.ne_of_lt (Stretch.shift_thin b (x-y) j) u)
    · exact b.symm
    · have r' : h r = r := push_left _ b
      have t' : h.dn (pull m d i) = pull m d i := pull_left _ (by omega)
      omega
  rw [e] at u j z
  exact ⟨e,v.gap u j z⟩

theorem pull_witness (p : Peak S x K g y) (b : p.down k q a j) : ∃ t, S k q a t := by
  have l := bound b
  rw [p.down_n] at l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with z|z
  · subst j
    rcases Nat.lt_or_ge a y with r|r
    · exact ⟨y,(p.left_iff r).mp b⟩
    · exact ⟨x,((p.right_iff r).mp b).1⟩
  · exact ⟨j,(p.down_same z).mp b⟩

theorem copied_witness (p : Peak S x K g y)
    (t : Same T p.down (x+1)) (l : y ≤ a) (u : a < x)
    (h : Slide B T y (x-y) (x+e+1)) (w : T.n = x+e+(x-y)+1)
    (b : T k q a j) : ∃ z, S k q a z := by
  rcases Nat.lt_or_ge j (x+1) with g'|g'
  · exact pull_witness p ((t g').mp b)
  have s := bound b
  have v : y < j-(x-y) := by omega
  rw [show j = push y (x-y) (j-(x-y)) by rw [push_right _ (Nat.le_of_lt v)]; omega] at b
  have r := ((shift_middle h (by omega : j-(x-y) < x+e+1) v l
    (by omega : a < y+(x-y))).mp b).1
  rw [Nat.add_sub_of_le (Nat.le_trans l (Nat.le_of_lt u))] at r
  exact pull_witness p ((t (Nat.lt_succ_self _)).mp r)

theorem Virtual.witness {p : Peak S x K g y} (v : Virtual p V)
    (l : a < y) (b : V k q a j) : ∃ z, S k q a z := by
  rcases Nat.lt_or_ge j (x+1) with g'|g'
  · exact pull_witness p ((v.start g').mp b)
  have w := v.width
  have s := bound b
  have yx := p.left
  have r := le b
  have g := shift_image (k:=k) (i:=a) (q:=q) v.packed (by omega : j-(x-y) < x+1)
  rw [push_left _ l,push_left _ (by omega : q < y),
    push_right _ (by omega : y ≤ j-(x-y)),Nat.sub_add_cancel (by omega : x-y ≤ j)] at g
  exact ⟨_,g.mp b⟩

end OneY.Normalization.Table
