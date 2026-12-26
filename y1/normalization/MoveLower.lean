import Carry

/-! # The child shifted past the cut can pay for a lowered copy -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

theorem Division.after_down (e : Division A B a H g x)
    (l : a < i) (w : i < j) (z : j ≤ x)
    (s : A.take (j+1) = F) (p : Peak F j K r y) (t : Touch p.down i j) :
    ∃ k q b, ∃ u : Peak (B.take (j+1+1)) (j+1) k q b,
      ShiftCover p.down u.down a 1 ∧ Touch u.down (i+1) (j+1) := by
  subst F
  obtain ⟨k,q,b,u,c⟩ := e.carry_down (Nat.lt_trans l w) z p
  have v := t.map c.inc
  change Touch _ (push a 1 i) (push a 1 j) at v
  rw [push_right _ (Nat.le_of_lt l),push_right _ (by omega : a ≤ j)] at v
  exact ⟨_,_,_,u,c,v⟩

theorem Peak.minus (p : Peak F x K r y) (b : F k q a x)
    (v : F n i a x) (s : k < n ∨ k = n ∧ q < i) : p.down k q a x := by
  by_cases z : p.down k q a x
  · exact z
  obtain ⟨l,u,_⟩ := Slice.lost p b z
  have h := p.high v
  have := h.1
  have := h.2.1
  rcases s with s|⟨s,t⟩
  · omega
  have w := h.2.1 (show n = K by omega)
  omega

end OneY.Normalization.Table
