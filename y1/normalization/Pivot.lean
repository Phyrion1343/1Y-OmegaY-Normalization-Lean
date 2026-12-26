import Slice

/-! # Locating a change outside the low-return case -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A D X Y : Table} {x K r y a d k q i j : Nat}

namespace Slice
variable {p : Peak A x K r y}
local notation "H" => Stretch.shift a d

theorem at_first (t : Slice p X D Y a d) (b : X k q a (a+d))
    (v : y = a) : A k q a x ∨ X K r a (a+d) := by
  subst y
  by_cases z : k < K ∨ k = K ∧ q ≤ r
  · exact .inl (bit_below t.pre (Nat.lt_succ_self _) b p.bit z)
  exact .inr (bit_below t.pre.symm (Nat.lt_succ_self _) p.bit b (by omega))

theorem gap_bit (t : Slice p X D Y a d) (h : y = a → ¬ X K r a (a+d))
    (u : (H).dn i = y) (l : i < (H).up y) (e : D k q i ((H).up y)) :
    p.down k ((H).dn q) y x := by
  have z : y = a := by
    change pull a d i = y at u
    change i < push a d y at l
    unfold push at l
    unfold pull at u
    split at l <;> split at u <;> omega
  have ui : pull a d i = a := u.trans z
  clear u
  subst y
  have u := ui
  change i < push a d a at l
  rw [push_base] at l
  have ai : a ≤ i := by unfold pull at u; split at u <;> omega
  change D k q i (push a d a) at e
  rw [push_base] at e
  have g := t.filled ai ((t.start t.anchor).mp e)
  have w := (t.at_first g rfl).resolve_right (h rfl)
  exact (p.right_iff (Nat.le_refl _)).mpr ⟨w,by
    rintro ⟨_,rfl,eq⟩
    change pull a d q = r at eq
    rw [eq] at g
    exact h rfl g⟩

theorem root_left (t : Slice p X D Y a d) (h : y = a → ¬ X K r a (a+d))
    (l : i < (H).up y) :
    D k q i (x+d) ↔ X k q i ((H).up y) := by
  have u := (H).strict p.left
  rw [t.fx] at u
  rw [← t.start u,← t.fx]
  have m := (H).adj.mpr (Nat.le_of_lt l)
  rw [t.floor (Nat.lt_succ_self _) (Nat.lt_of_le_of_lt m p.left)]
  rcases Nat.eq_or_lt_of_le m with b|b
  · constructor
    · rintro ⟨⟨_,z⟩,_⟩
      unfold Stop at z;rw [b] at z
      exact z.resolve_left (Nat.ne_of_lt l)
    · intro z
      refine ⟨⟨t.floor.root_stop (root z) (Nat.lt_succ_of_lt p.left),
        .inr (by rw [b];exact z)⟩,?_⟩
      rw [b];exact t.gap_bit h b l z
  · rw [p.left_iff b,t.floor (Nat.lt_succ_of_lt p.left) b,p.down_same p.left]

theorem pivot (t : Slice p X D Y a d) (h : y = a → ¬ X K r a (a+d))
    (g : Diff D X (x+d) i) : i = (H).up y := by
  refine Nat.le_antisymm (t.changed g) (Nat.le_of_not_lt ?_)
  intro l
  obtain ⟨k,q,b,c⟩ := g.bit
  have u := (H).strict p.left
  rw [t.fx] at u
  obtain ⟨z,_,_,f,w,v,m⟩ := t.ordered u l b (fun r' => c ((t.root_left h l).mpr r'))
  exact m ((g.right f).mp ((t.root_left h w).mpr v))

theorem saturated_row (t : Slice p X D Y a d) (h : X K q ((H).up y) (x+d))
    (v : (H).dn q = r) (s : Stop X (H) K q q) :
    X K ((H).up r) ((H).up y) (x+d) ∨
    (r = a ∧ X K a a (a+d) ∧ X K a ((H).up y) (x+d)) := by
  unfold Stop at s
  rw [v] at s
  rcases s with u|u
  · left; rwa [← u]
  have l := lt u
  have z : r = a := by
    change pull a d q = r at v
    change q < push a d r at l
    unfold push at l
    unfold pull at v
    split at l <;> split at v <;> omega
  have vq : pull a d q = a := v.trans z
  clear v
  subst r
  have v := vq
  change X K q q (push a d a) at u
  rw [push_base] at u
  have aq : a ≤ q := by unfold pull at v;split at v <;> omega
  have w := t.filled aq u
  rw [v] at w
  refine .inr ⟨rfl,w,?_⟩
  rcases Nat.eq_or_lt_of_le aq with e|e
  · rwa [← e] at h
  exact refine h (prior w u e)

end Slice

end OneY.Normalization.Table
