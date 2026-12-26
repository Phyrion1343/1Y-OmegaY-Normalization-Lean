import Rebase

/-!
# Lifting an embedding from a suffix to the entire changed background

The given map on original words is held fixed on its embedded prefix
columns. New columns inside the enlarged background map identically.
-/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Rebase
variable {A B C : Table} {m k q i j t : Nat} {f : Stretch} {g : Nat → Nat}

def lifted (f : Stretch) (g : Nat → Nat) (m i : Nat) :=
  if i < f m then i else g (f.dn i)

theorem lifted_image (pre : ∀ t, t < m → f t = g t) (j : Nat) :
    lifted f g m (f j) = g j := by
  unfold lifted
  rw [f.project]
  split
  · rename_i l
    exact pre _ (Nat.lt_of_not_ge (fun t => Nat.not_le.mpr l (f.mono t)))
  · rfl

theorem project_ok (h : Rebase A B f m) (l : f m ≤ j) (a : j < B.n) :
    m ≤ f.dn j ∧ f.dn j < A.n := by
  obtain ⟨e,w⟩ := h.linear.back l
  exact ⟨by omega,h.below (by rwa [e])⟩

theorem lifted_range (h : Rebase A B f m) (t : Injects A C g)
    (wide : f m ≤ C.n) {i} (e : i < B.n) : lifted f g m i < C.n := by
  unfold lifted
  split
  · omega
  · exact t.bound (h.project_ok (by omega) e).2

theorem lifted_lt (h : Rebase A B f m) (t : Injects A C g)
    (hi : ∀ j, m ≤ j → j < A.n → f m ≤ g j)
    (l : i < j) (w : j < B.n) : lifted f g m i < lifted f g m j := by
  rcases Nat.lt_or_ge j (f m) with e|e
  · simp [lifted,e,Nat.lt_trans l e,l]
  obtain ⟨a,b⟩ := h.project_ok e w
  have j' : ¬ j < f m := Nat.not_lt.mpr e
  simp only [lifted,if_neg j']
  split
  · exact Nat.lt_of_lt_of_le (by assumption) (hi _ a b)
  · apply t.inc _ b
    exact Nat.lt_of_not_ge (fun r => Nat.not_le.mpr l
      ((h.linear.back e).1 ▸ (h.linear.back (i:=i) (by omega)).1 ▸ f.mono r))

theorem lifted_stop (h : Rebase A B f m)
    (pre : ∀ t, t < m → f t = g t) (same : Same B C (f m))
    (a : m ≤ j) (e : B k q i (f j)) :
    lifted f g m i = g (f.dn i) ∨ C k (lifted f g m q) (lifted f g m i) (g (f.dn i)) := by
  rcases Nat.lt_or_ge i (f m) with l|l
  · have t := h.early a e l
    rw [← pre _ t,show lifted f g m i = i from if_pos l,
        show lifted f g m q = q from if_pos (Nat.lt_of_le_of_lt (le e) l)]
    rcases ((h.rel a).mp e).1.2 with r|b
    · exact .inl r
    · exact .inr ((same (f.strict t)).mp b)
  · exact .inl (if_neg (Nat.not_lt.mpr l))

theorem lift_embedding (h : Rebase A B f m) (t : Injects A C g)
    (pre : ∀ i, i < m → f i = g i)
    (hi : ∀ j, m ≤ j → j < A.n → f m ≤ g j)
    (wide : f m ≤ C.n) (same : Same B C (f m)) :
    Injects B C (lifted f g m) := by
  refine ⟨fun e => h.lifted_range t wide e,fun l e => h.lifted_lt t hi l e,?_⟩
  intro k q i j hj e
  rcases Nat.lt_or_ge j (f m) with l|l
  · have il := Nat.lt_trans (lt e) l
    have ql := Nat.lt_of_le_of_lt (le e) il
    simp only [lifted,if_pos l,if_pos il,if_pos ql]
    exact (same l).mp e
  obtain ⟨u,w⟩ := h.project_ok l hj
  have a : B k q i (f (f.dn j)) := by rw [(h.linear.back l).1]; exact e
  have b := t.apply ((h.rel u).mp a).2
  rw [show lifted f g m j = g (f.dn j) from if_neg (Nat.not_lt.mpr l)]
  have mapped : C k (lifted f g m q) (g (f.dn i)) (g (f.dn j)) := by
    rcases h.lifted_stop pre same u (root a) with r|r
    · rw [r]; exact b
    · exact refine b r
  rcases h.lifted_stop pre same u a with r|r
  · rw [r]; exact mapped
  · exact trans r mapped

end Rebase
end OneY.Normalization.Table
