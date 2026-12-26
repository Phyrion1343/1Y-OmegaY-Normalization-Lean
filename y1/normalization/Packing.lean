import Group

/-! # Existence of grouped extensions of finite tables -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B C : Table} {f : Stretch} {n m k K q p i j t : Nat}

theorem Stop.lower (b : Stop B f k q i) (a : B k p p q) : Stop B f k p i := by
  rcases b with e|t
  · exact .inl e
  · exact .inr (refine t a)

theorem Stop.prior (b : Stop B f k q q) (a : B k p p q) : B k p p (f (f.dn q)) := by
  rcases b with e|t
  · simpa only [← e] using a
  · exact trans a (refine t a)

theorem Stop.layer (b : Stop B f K q i) (l : k < K) : Stop B f k i i := by
  rcases b with e|t
  · exact .inl e
  · exact .inr (Table.layer t l)

def widened (A B : Table) (f : Stretch) (n : Nat) : Column := fun k q i =>
  Admit B f k q i ∧ A k (f.dn q) (f.dn i) n

theorem widened_le (h : widened A B f n k q i) : q ≤ i := by
  rcases h.1.2 with e|b
  · exact Nat.le_trans (f.adj.mp (le h.2)) (Nat.le_of_eq e.symm)
  · exact le b

theorem widened_lt (h : widened A B f n k q i) : i < f n := f.before (lt h.2)

namespace Packed

theorem fits_widened (h : Packed A B f n) :
    Fits B.bit (f n) (widened A B f n) := by
  obtain ⟨m,g⟩ := A.finite
  refine ⟨fun e => ⟨widened_le e,widened_lt e⟩,?_,?_,?_,?_,?_,m,fun e => g e.2⟩
  · intro k q i a l
    exact h.local_src a.1 l (lt a.2) (source a.2)
  · intro k q i a b l
    have e : B k q q (f (f.dn i)) := by
      rcases Nat.eq_or_lt_of_le (f.dn_mono (Nat.le_of_lt l)) with u|u
      · have v := a.1.1
        unfold Stop at v
        rw [u] at v
        exact v.resolve_left (Nat.ne_of_lt (Nat.lt_of_lt_of_le l (f.infl _)))
      · exact (h (lt b.2) u).mpr ⟨a.1,prior a.2 b.2 u⟩
    rcases b.1.1 with v|v
    · rw [v]; exact e
    · exact prior e v l
  · intro k q i j a l
    have z : B k q i j ↔ B k q i (f (f.dn j)) := by
      rcases a.1.2 with e|e
      · exact congrArg (fun t => B k q i t) e |>.to_iff
      · exact (branch e l).symm
    rw [z]
    rcases Nat.eq_or_lt_of_le (f.dn_mono (Nat.le_of_lt l)) with e|e
    · constructor
      · rintro ⟨⟨_,h'⟩,_⟩
        unfold Stop at h'
        rw [e] at h'
        exact h'.resolve_left (Nat.ne_of_lt (Nat.lt_of_lt_of_le l (f.infl _)))
      · intro h'
        exact ⟨⟨a.1.1,.inr (by rw [e]; exact h')⟩,by rw [e]; exact a.2⟩
    · rw [h (lt a.2) e]
      exact and_congr_right (fun _ => branch a.2 e)
  · intro k p q i a b
    have hq := Nat.lt_of_le_of_lt (le a.2) (lt a.2)
    have z := a.1.1.prior b
    refine ⟨⟨h.root_stop z hq, a.1.2.lower b⟩,?_⟩
    rcases Nat.eq_or_lt_of_le (f.dn_mono (Nat.le_of_lt (lt b))) with e|e
    · rw [e]; exact a.2
    · exact refine a.2 (h.under z hq e)
  · intro k K q i a l
    exact ⟨⟨a.1.2.layer l,a.1.2.layer l⟩,layer a.2 l⟩

def next (h : Packed A B f n) : Table := B.put (f n) _ h.fits_widened

@[simp] theorem next_n (h : Packed A B f n) : h.next.n = f n+1 := rfl
theorem next_same (h : Packed A B f n) : Same h.next B (f n) := put_same _

theorem next_packed (h : Packed A B f n) : Packed A h.next f (n+1) := by
  intro k q i j l u
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt'
  · unfold next
    rw [put_last]
    change Admit B f k q i ∧ A k (f.dn q) (f.dn i) j ↔ Admit h.next f k q i ∧ _
    refine and_congr_left fun e => ?_
    have t := Nat.lt_of_le_of_lt (f.mono (le e)) (f.strict u)
    have w := f.strict u
    simp only [Admit,Stop,h.next_same t,h.next_same w]
  · exact h.same h.next_same.symm (fun _ t => f.strict t) lt' u

/-- Insert more endpoint columns. Columns up to the first new endpoint
stay fixed, including positions of the enlarged background. -/
theorem extend (h : Packed A B f n) (l : n ≤ m) :
    ∃ C : Table, Same C B (f n) ∧ Packed A C f (m+1) ∧ C.n = f m+1 := by
  induction l with
  | refl => exact ⟨h.next,h.next_same,h.next_packed,rfl⟩
  | @step m l ih =>
    obtain ⟨D,e,p,_⟩ := ih
    exact ⟨p.next,(p.next_same.restrict (f.mono (Nat.le_succ_of_le l))).trans e,p.next_packed,rfl⟩
end Packed
end OneY.Normalization.Table
