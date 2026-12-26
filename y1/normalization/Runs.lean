import Retain

/-! # Removing a run of independent copies before a return -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F : Table} {k q a d n m i j K r : Nat}

theorem Free.common (h : Free A a d) (g : Free B a m)
    (s : Same B A (a+m)) (w : d ≤ m) : Free B a d := by
  intro k q i j l v t b
  rcases Nat.lt_or_ge j (a+m) with u|u
  · exact h l v t ((s u).mp b)
  exact g l (by omega) u b

theorem push_twice (a d m i : Nat) :
    push a m (push a d i) = push a (m+d) i := by
  unfold push;repeat' split
  all_goals omega

theorem Ins.backup (h : Ins F A a (m+d)) (g : Ins F C a d)
    (s : Same C F (a+d)) (l : Free A a m) (t : Slide F A a m (a+d)) :
    Ins C A a m := by
  have v := h.size
  refine ⟨by rw [g.width];omega,by rw [g.width,h.width];omega,?_,l⟩
  intro k q i j w
  rcases Nat.lt_or_ge j (a+d) with b|b
  · exact (shift_image t b).trans (s b).symm
  have sj : push a d (j-d) = j := by rw [push_right _ (by omega : a ≤ j-d)];omega
  have e : ∀ i, push a d (pull a d i) = i →
      push a (m+d) (pull a d i) = push a m i :=
    fun i z => by rw [← push_twice,z]
  by_cases u : push a d (pull a d i) = i ∧ push a d (pull a d q) = q
  · have z := (h.rel (k:=k) (q:=pull a d q) (i:=pull a d i) (j:=j-d)).trans g.rel.symm
    rwa [e i u.1,e q u.2,← push_twice,sj,u.1,u.2] at z
  apply iff_of_false
  · intro z
    have w' : ∀ {p k q}, A k q (push a m p) (push a m j) → push a d (pull a d p) = p := by
      intro p k q y
      rcases Nat.lt_or_ge p a with c|c
      · rw [pull_left _ (Nat.le_of_lt c),push_left _ c]
      rw [push_right _ c,push_right _ (by omega : a ≤ j)] at y
      exact push_pull (Nat.le_of_not_lt fun n => h.free (by omega) (by omega) (by omega) y)
    exact u ⟨w' z,w' (root z)⟩
  · intro z
    rw [← sj] at z
    exact u ⟨g.free.undo z,g.free.undo (root z)⟩

theorem Ins.many (h : Ins F A a (n*d)) (p : Peak F (a+d) K r a)
    (w : F.n = a+d+1) (t : ∀ b, b < n → Slide F A a (b*d) (a+d))
    (free : ∀ b, b < n → Free A a (b*d)) : Uniform A F a := by
  induction n generalizing A with
  | zero =>
    rw [Nat.zero_mul] at h
    have eq := h.unique (Ins.id h.size) (by rw [Nat.add_zero];exact h.same)
    rw [eq];exact Uniform.refl _ _
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨C,g,s⟩ := Ins.build (Same.refl F a) (d:=d) (by omega) h.size
    have b := h.backup g s (free n (by omega)) (t n (by omega))
    obtain ⟨B,u,z⟩ := Ins.build h.same (d:=n*d) (by rw [h.width];omega) h.size
    have e := (g.at_root p w s).insert b u z.symm
    refine e.trans (ih u ?_ ?_) (by rw [u.width];omega) (z.restrict (by omega))
    · intro j v
      apply Packed.same (t j (by omega)) z.symm
      intro i l
      have l' := Nat.mul_le_mul_right d v
      rw [Nat.succ_mul] at l'
      change push _ _ _ < _
      unfold push;split <;> omega
    · intro j v
      exact (free j (by omega)).common u.free z (Nat.mul_le_mul_right d (Nat.le_of_lt v))

end OneY.Normalization.Table
