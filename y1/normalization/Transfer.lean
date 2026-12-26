import Embedding

/-! # Synchronous transfer to any number of lifted copies -/
namespace OneY.Normalization
open Table CopyCoordinates
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Matched
variable {C D : Context} {f : Nat → Nat} {i j b k q : Nat}
local notation "F" => image C D f
local notation "S" => Stretch.shift C.y (b*C.length)
local notation "T" => Stretch.shift D.y (b*D.length)

theorem located (h : Matched C D f) (l : i ≤ C.x) (b : Nat) :
    F (push C.y (b*C.length) i) = push D.y (b*D.length) (f i) := h.move l b

theorem cut_image (h : Matched C D f) : F C.y = D.y :=
  (h.original (Nat.le_of_lt C.root_lt_last)).trans h.cut

theorem cut_move (h : Matched C D f) (b : Nat) :
    F (C.y+b*C.length) = D.y+b*D.length := by
  have e := h.located (Nat.le_of_lt C.root_lt_last) b
  rwa [h.cut,push_base,push_base] at e

theorem shrink_image (h : Matched C D f) (w : i ≤ C.width b) :
    (T).dn (F i) = f ((S).dn i) := by
  change pull D.y (b*D.length) (F i) = f (pull C.y (b*C.length) i)
  rcases Nat.lt_or_ge i C.y with l|l
  · have a : F i < D.y := by rw [← h.cut_image]; exact h.strict l
    rw [pull_left _ (Nat.le_of_lt a),pull_left _ (Nat.le_of_lt l),
      h.original (Nat.le_of_lt (Nat.lt_trans l C.root_lt_last))]
  rcases Nat.le_total i (C.y+b*C.length) with u|u
  · have a : D.y ≤ F i := by
      rw [← h.cut_image]
      rcases Nat.eq_or_lt_of_le l with e|t
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (h.strict t)
    have c : F i ≤ D.y+b*D.length := by
      rw [← h.cut_move]
      rcases Nat.eq_or_lt_of_le u with e|t
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (h.strict t)
    rw [pull_gap a c,pull_gap l u,h.cut]
  · have e : pull C.y (b*C.length) i ≤ C.x :=
      pull_le_iff.mpr (by rw [push_right _ (Nat.le_of_lt C.root_lt_last)]; exact w)
    have a := h.located e b
    rw [push_pull u] at a
    rw [a,pull_push]

variable {A B X Y : Table}

theorem shift_stop_map (h : Matched C D f) (_l : i ≤ C.width b)
    (p : Carries X Y F (C.y+b*C.length+1)) (e : Stop X S k q i) :
    Stop Y T k (F q) (F i) := by
  rcases Nat.lt_or_ge i C.y with lt|lt
  · exact stop_outside _ _ _ (.inl (by rw [← h.cut_image]; exact h.strict lt))
  rcases Nat.lt_or_ge i (C.y+b*C.length) with u|u
  · have s : D.y ≤ F i := by
      rw [← h.cut_image]
      rcases Nat.eq_or_lt_of_le lt with rfl|t
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (h.strict t)
    have v : F i < D.y+b*D.length := by rw [← h.cut_move]; exact h.strict u
    rw [shift_stop _ _ _ s v,← h.cut_move]
    exact p (Nat.lt_succ_self _) ((shift_stop _ _ _ lt u).mp e)
  · apply stop_outside _ _ _ (.inr _)
    rw [← h.cut_move]
    rcases Nat.eq_or_lt_of_le u with e|t
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (h.strict t)

theorem add_band (h : Matched C D f)
    (m : Carries A B f (C.x+1)) (a : Packed A X S (C.x+1))
    (t : Packed B Y T (D.x+1)) (p : Carries X Y F (C.y+b*C.length+1)) :
    Carries X Y F (C.width b+1) := by
  intro k q i j lj e
  by_cases s : j ≤ C.y+b*C.length
  · exact p (Nat.lt_succ_of_le s) e
  let v := j-b*C.length
  have hj : j ≤ C.width b := Nat.le_of_lt_succ lj
  have l : C.y < v := by unfold v; omega
  have u : v ≤ C.x := by unfold v; unfold Context.width at hj; omega
  have eq : (S).up v = j := by
    change push C.y (b*C.length) v = j
    rw [push_right _ (Nat.le_of_lt l)]; unfold v; omega
  have vi : (S).dn i < v := by
    change pull C.y (b*C.length) i < v
    have := Table.lt e
    unfold pull v; split <;> omega
  have wi := Nat.le_trans (Nat.le_of_lt (Table.lt e)) hj
  have wq := Nat.le_trans (Table.le e) wi
  have w : (T).dn (F i) < f v := by
    rw [h.shrink_image wi]
    exact h.inc vi u
  rw [← eq] at e ⊢
  have fr : F ((S).up v) = (T).up (f v) := h.located u b
  rw [fr,t (Nat.lt_succ_of_le (h.le_last u)) w,
      h.shrink_image wi,h.shrink_image wq]
  obtain ⟨⟨atq,ati⟩,old⟩ := (a (Nat.lt_succ_of_le u) vi).mp e
  exact ⟨⟨h.shift_stop_map wq p atq,h.shift_stop_map wi p ati⟩,
    m (Nat.lt_succ_of_le u) old⟩

theorem all_bands {n : Nat} (h : Matched C D f)
    (m : Carries A B f (C.x+1))
    (a : Tiles A X C.y C.x n) (t : Tiles B Y D.y D.x n) :
    Carries X Y F (C.width n+1) := by
  induction n with
  | zero =>
    intro k q i j lj e
    have jx : j ≤ C.x := by unfold Context.width at lj; simp at lj; omega
    have ix := Nat.le_trans (Nat.le_of_lt (Table.lt e)) jx
    rw [h.original jx,h.original ix,h.original (Nat.le_trans (Table.le e) ix)]
    exact (t.start (Nat.lt_succ_of_le (h.le_last jx))).mpr
      (m (Nat.lt_succ_of_le jx) ((a.start (Nat.lt_succ_of_le jx)).mp e))
  | succ n ih =>
    have v := ih (a.restrict (Nat.le_succ _)) (t.restrict (Nat.le_succ _))
    apply h.add_band m (a.block (n+1) (Nat.le_refl _)) (t.block (n+1) (Nat.le_refl _))
    have w : C.width n = C.y+(n+1)*C.length := Table.border_succ C.root_lt_last n
    rwa [w] at v

end Matched
end OneY.Normalization
