import Cap

/-! # A new column at a prescribed extraction level -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S T : Table} {r K c L y i q k m : Nat}

/-- Insert the column that agrees with r to its left and has top
label (K,r) at r. The rest is the usual slide. -/
structure Pin (A B : Table) (r K : Nat) : Prop where
  moved : Rebase A B (Stretch.shift r 1) (r+1)
  same : Same B A (r+1)
  link : B K r r (r+1)
  cap : ∀ {k q}, B k q r (r+1) → k ≤ K

namespace Pin

def extra (A : Table) (r K : Nat) : Column := fun k q i =>
  A k q i r ∨ (i = r ∧ k ≤ K ∧ (q = r ∨ A k q q r))

theorem fits (A : Table) (r K : Nat) : Fits A.bit (r+1) (extra A r K) := by
  obtain ⟨m,t⟩ := A.finite
  have early : ∀ {k q i}, i < r → (extra A r K k q i ↔ A k q i r) := by
    intro k q i l
    exact or_iff_left (fun p => Nat.ne_of_lt l p.1)
  refine ⟨?_,?_,?_,?_,?_,?_,m+K+1,?_⟩
  · rintro k q i (b|⟨e,l,h|h⟩)
    · exact ⟨le b,Nat.lt_succ_of_lt (lt b)⟩
    · omega
    · have := lt h; omega
  · rintro k q i (b|⟨e,l,h|h⟩) u
    · exact source b u
    · omega
    · rwa [e]
  · rintro k q g b (c|⟨e,_,_⟩) l
    · exact prior ((early (Nat.lt_trans l (lt c))).mp b) c l
    · rw [e];exact (early (by omega : q < r)).mp b
  · rintro k q i j (b|⟨e,_,_⟩) l
    · exact (early (Nat.lt_trans l (lt b))).trans (branch b l)
    · rw [e];exact early (by omega)
  · rintro k q g i (b|⟨e,l,h|h⟩) c
    · exact .inl (refine b c)
    · exact .inr ⟨e,l,.inr (by rwa [← h])⟩
    · exact .inr ⟨e,l,.inr (trans c (refine h c))⟩
  · rintro k L q i (b|⟨e,l,_⟩) u
    · exact .inl (layer b u)
    · exact .inr ⟨e,by omega,.inl e⟩
  · rintro k q i (b|⟨_,l,_⟩)
    · have := t b;omega
    · omega

theorem exists_of_lt (l : r < A.n) (K : Nat) : ∃ B, Pin A B r K := by
  let T := A.put (r+1) _ (fits A r K)
  have pre : Same T A (r+1) := put_same _
  have last : ∀ {k q i}, T k q i (r+1) ↔ extra A r K k q i := put_last _
  have p : Slide A T r 1 (r+1) :=
    initial_slide (pre.restrict (Nat.le_succ _)) (by
      intro k q i t
      exact last.trans (or_iff_left (fun e => Nat.ne_of_lt t e.1)))
  obtain ⟨B,h,s⟩ := Rebase.build
    (by change push r 1 (r+1) ≤ r+1+1;rw [push_right _ (Nat.le_succ _)];omega)
    p ((Stretch.linear_shift _ _).sub (Nat.le_succ _)) l
  have f : (Stretch.shift r 1).up (r+1) = r+1+1 := push_right _ (Nat.le_succ _)
  rw [f] at s
  have u := Nat.lt_succ_self (r+1)
  refine ⟨B,h,(s.restrict (Nat.le_succ _)).trans pre,
    (s u).mpr (last.mpr (.inr ⟨rfl,Nat.le_refl _,.inl rfl⟩)),?_⟩
  intro k q z
  rcases last.mp ((s u).mp z) with a|⟨_,g,_⟩
  · exact False.elim (Nat.lt_irrefl _ (lt a))
  · exact g

local notation "F" => Stretch.shift r 1

theorem up (h : Pin A B r K) : B.n = A.n+1 :=
  h.moved.width.trans (push_right _ (Nat.le_of_lt (show r < A.n from h.moved.size)))

theorem tail (h : Pin A B r K) (l : r < m) (s : m ≤ A.n) :
    Rebase A B (F) m := h.moved.later l s

theorem limit (h : Pin A B r K) (u : Cap A y L c) :
    Cap B ((F).up y) L (push (r+1) 1 c) := by
  have o := u.valid
  rcases Nat.lt_or_ge y r with t|t
  case inr =>
    rw [push_right _ (by omega : r+1 ≤ c)]
    have e : (F).up c = c+1 := push_right _ (by omega)
    rw [← e]
    exact u.mapped h.moved ((Stretch.linear_shift _ _).sub t)
  have e : (F).up y = y := push_left _ t
  rw [e]
  refine ⟨by unfold push;split <;> omega,?_⟩
  intro k q i j jc yi ic b
  rcases Nat.lt_or_ge r j with l|l
  case inr =>
    unfold push at jc ic;split at jc <;> split at ic <;> try omega
    exact u.check jc yi ic ((h.same (Nat.lt_succ_of_le l)).mp b)
  have a : (F).up (j-1) = j := by
    change push r 1 (j-1) = j;rw [push_right _ (by omega : r ≤ j-1)];omega
  have z := lt b
  have cj : c ≤ j-1 := by unfold push at jc;split at jc <;> omega
  have lo : y ≤ (F).dn i := by
    change y ≤ pull r 1 i;unfold pull;split <;> omega
  have hi : (F).dn i < c := by
    change pull r 1 i < c;unfold pull;unfold push at ic;split at ic <;> split <;> omega
  rw [← a] at b
  have b' := h.moved.packed.under b (h.moved.below (bound b)) (Nat.lt_of_lt_of_le hi cj)
  obtain ⟨a',w⟩ := u.check cj lo hi b'
  have hi' := (F).adj.mp (Nat.le_of_eq a')
  rw [e] at hi'
  exact ⟨Nat.le_antisymm hi' yi,w⟩

theorem gap (l : (F).dn i = y) (v : i < (F).up y) :
    y = r ∧ i = r := by
  change pull r 1 i = y at l
  change i < push r 1 y at v
  unfold push at v;unfold pull at l
  split at l <;> split at v <;> omega

theorem along (h : Pin A B r K) (e : B k q ((F).up y) i) (t : r ≤ y) :
    ∃ j, A k ((F).dn q) y j := by
  have l := lt e
  have a : (F).up (i-1) = i := by
    change push r 1 (i-1) = i
    change push r 1 y < i at l
    rw [push_right _ t] at l;rw [push_right _ (by omega : r ≤ i-1)];omega
  rw [← a] at e
  have b := h.moved.packed.under e (h.moved.below (bound e))
    (by rw [Stretch.project];rw [← a] at l; exact Nat.lt_of_not_ge (fun z => Nat.not_le.mpr l ((F).mono z)))
  rw [Stretch.project] at b
  exact ⟨_,b⟩

end Pin

end OneY.Normalization.Table
