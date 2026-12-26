import Commuting
import Period

/-! # Cancellation after the last widened group, and the columns at all seams -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C : Table} {m n k q i x y K r b : Nat} {f g : Stretch}

/-- Recover a grouped map from a commuting square. The enlarged
prefix is checked separately. Past the cut each endpoint is isolated. -/
theorem Packed.cancel (h : Packed A B f n) (s : Packed A C (g.comp f) n)
    (l : f.Linear m) (t : m < n) (a : Packed B C g (f m+1)) : Packed B C g (f n) := by
  suffices ∀ j, m+1 ≤ j → j ≤ n → Packed B C g (f j) from this n t (Nat.le_refl _)
  intro j lo
  induction lo with
  | refl => intro _; rw [l.succ (Nat.le_refl m)]; exact a
  | @step j b ih =>
    intro w
    have u := ih (by omega)
    rw [l.succ (Nat.le_of_lt b : m ≤ j)]
    intro k q i v hv r
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with z|z
    · subst v
      have hi := l.thin b r
      have o : (g.comp f).dn i < j := hi
      have e : j < n := w
      rw [h e hi]
      change C k q i ((g.comp f).up j) ↔ _
      rw [s e o,← and_assoc]
      exact and_congr_left fun p => u.admit_comp (f.strict hi) (le p)
    · exact u z r

theorem Packed.cancel_point (h : Packed A B f (x+1)) (s : Packed A C (g.comp f) (x+1))
    (l : f.Linear m) (t : m ≤ x) (a : Packed B C g (f m+1)) : Packed B C g (f x+1) := by
  have e := h.cancel s l (Nat.lt_succ_of_le t) a
  rwa [l.succ t] at e

theorem commute_at (l : f.Linear y) (d : Nat) :
    (Stretch.shift (f y) d).comp f = f.comp (Stretch.shift y d) :=
  (commute l d).symm

theorem Tiles.seam (p : Peak A x K r y) (h : Tiles p.down B y x n)
    (l : b ≤ n) (a : i ≤ y) : B k q i (border x y b) ↔ p.down k q i x := by
  have u := p.left
  rcases Nat.eq_or_lt_of_le a with e|e
  · subst i
    induction b with
    | zero => simpa [border] using (h.start (k:=k) (q:=q) (i:=y) (Nat.lt_succ_self _))
    | succ b ih =>
      have t : y+(b+1)*(x-y) = border x y b := (border_succ u b).symm
      have v := shift_middle (k:=k) (q:=q) (h.block (b+1) l) (Nat.lt_succ_self _) u
        (Nat.le_refl _) (show y < y+(b+1)*(x-y) by rw [t]; have := border_ge x y b; omega)
      rw [push_right _ (Nat.le_of_lt u),t] at v
      have hb : B k q y (border x y b) ↔ p.down k q y x := ih (by omega)
      rw [hb] at v
      exact v.trans (and_iff_left_of_imp (by
        intro z; rw [pull_left _ (le z)]; exact z))
  · by_cases t : q ≤ i
    · have v := shift_image (k:=k) (q:=q) (i:=i) (h.block b l) (Nat.lt_succ_self _)
      rw [push_left _ e,push_left _ (by omega : q < y),push_right _ (Nat.le_of_lt u)] at v
      exact v
    · exact iff_of_false (fun z => t (le z)) (fun z => t (le z))

end OneY.Normalization.Table
