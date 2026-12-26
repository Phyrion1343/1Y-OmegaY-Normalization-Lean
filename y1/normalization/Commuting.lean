import Mixed

/-! # Changing the background commutes with an independent insertion -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C D X Y : Table} {m d i : Nat} {f : Stretch}

theorem add_on (h : f.Linear m) (l : m ≤ i) (d : Nat) : f (i+d) = f i+d := by
  rw [h.diff l (by omega : i ≤ i+d)]; omega

theorem commute (h : f.Linear m) (d : Nat) :
    f.comp (Stretch.shift m d) = (Stretch.shift (f m) d).comp f := by
  apply Stretch.ext_up
  intro i
  change f (push m d i) = push (f m) d (f i)
  rcases Nat.lt_or_ge i m with l|l
  · rw [push_left _ l,push_left _ (f.strict l)]
  · rw [push_right _ l,push_right _ (f.mono l),add_on h l]

theorem Rebase.unique (a : Rebase A B f m) (b : Rebase A C f m)
    (s : Same B C (f m)) : B = C :=
  (a.same_tail b s (Same.refl _ _) a.size).eq a.width b.width

/-- A prefix change transports each independent insertion to the same slot. -/
theorem Ins.rebased (h : Ins A B m d) (a : Rebase A X f m)
    (b : Rebase B Y f m) (s : Same Y X (f m)) : Ins X Y (f m) d := by
  have l : m+d ≤ B.n := by rw [h.width]; have := h.size; omega
  have w : f m+d ≤ Y.n := by
    rw [b.width,← add_on b.linear (Nat.le_refl _)]
    exact f.mono l
  obtain ⟨Z,t,u⟩ := Ins.build s w a.before
  have v : (Stretch.shift m d).up m = m+d := push_base _ _
  have r := h.rebase.comp (b.later (by rw [v];omega) (by rwa [v]))
  rw [commute a.linear] at r
  have z : Y = Z := r.unique (a.comp t.rebase) (by
    change Same Y Z (push (f m) d (f m)); rw [push_base]; exact u.symm)
  rw [z]; exact t

theorem Ins.middle (a : Ins A B m d) (b : Ins C D m d)
    (p : Same B D (m+d)) (t : Same A C A.n) :
    Same B D B.n := by
  rw [a.width]; exact a.cmp b p t a.size

theorem Rebase.keep_cut (a : Rebase A B f m) (d : Nat) (w : m+d ≤ A.n) :
    Rebase (A.take (m+d)) (B.take (f m+d)) f m := by
  have z := a.trim (by omega) w
  rwa [add_on a.linear (Nat.le_refl _)] at z

theorem Rebase.lift_cut (a : Rebase A B f m) (d : Nat) (w : m+d ≤ A.n)
    (t : Same A C (m+d)) (c : m+d ≤ C.n) :
    Rebase (C.take (m+d)) (B.take (f m+d)) f m := by
  have z := a.keep_cut d w
  have eq : A.take (m+d) = C.take (m+d) :=
    ((take_same _ _).trans (t.trans (take_same _ _).symm)).eq (Nat.min_eq_left w) (Nat.min_eq_left c)
  rwa [← eq]

end OneY.Normalization.Table
