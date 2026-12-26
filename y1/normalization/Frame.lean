import Exact

/-! # Sliding a suffix after changing the common background -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {k q i a d K r n : Nat} {f : Stretch}

/-- Every new bit in the enlarged group of a is allowed through the
connection from a to the next anchor. This is condition (20) in bits. -/
def Within (X B : Table) (f : Stretch) (a d : Nat) :=
  ∀ ⦃k q i⦄, f.dn i = a → i < f a → B k q i (f a) → X k (f.dn q) a (a+d)

/-- The group of r has no new root on extraction layer K. -/
def Clear (B : Table) (f : Stretch) (K r : Nat) : Prop :=
  ∀ ⦃q⦄, f.dn q = r → Stop B f K q q → q = f r

theorem clear_right (B : Table) (l : f.Linear a) (h : a < r) (K : Nat) :
    Clear B f K r := by
  intro i g _
  have u := f.infl i
  rw [g] at u
  exact Nat.le_antisymm u (Nat.le_of_not_lt (fun z => Nat.ne_of_lt (l.thin h z) g))

theorem Clear.same (h : Clear B f K r) (e : Same Y B (f a+1)) (l : f.Linear a) :
    Clear Y f K r := by
  rcases Nat.lt_or_ge a r with v|v
  · exact clear_right _ l v _
  intro q z u
  exact h z (by unfold Stop at u ⊢; rw [z] at u ⊢; rw [← e (Nat.lt_succ_of_le (f.mono v))]; exact u)

theorem Rebase.transport_anchor (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d) (dpos : 0 < d)
    (old : ∀ {k q i}, i < a → (X k q i (a+d) ↔ X k q i a)) (e : i < f a) :
    Y k q i (f a+d) ↔ B k q i (f a) := by
  have ad : a+1 ≤ a+d := by omega
  have b := f.adj.mpr (Nat.le_of_lt e)
  by_cases qi : q ≤ i
  case neg => exact iff_of_false (fun h => qi (le h)) (fun h => qi (le h))
  rw [← add_on l (Nat.le_refl a),c.rel ad,← pre (Nat.lt_succ_self _)]
  rcases Nat.eq_or_lt_of_le b with g|g
  · rw [g]
    constructor
    · rintro ⟨⟨_,u⟩,_⟩
      unfold Stop at u; rw [g] at u
      exact u.resolve_left (Nat.ne_of_lt e)
    · intro u
      have t : a < X.n := c.size
      exact ⟨⟨c.packed.root_stop (root u) t,.inr (by rw [g];exact u)⟩,
        gap g e ((pre (Nat.lt_succ_self _)).mp u)⟩
  · rw [old g,c.packed (show a < X.n from c.size) g]

theorem Rebase.transport_slide (h : Slide A X a d n) (b : Rebase A B f (a+1))
    (c : Rebase X Y f (a+1)) (l : f.Linear a) (pre : Same Y B (f a+1))
    (gap : Within X B f a d) (dpos : 0 < d) (an : a < n)
    (na : n ≤ A.n) (nx : n+d ≤ X.n)
    (orig : Same X A (a+1)) : Slide B Y (f a) d (f n) := by
  have j := Packed.comp h c.packed (by
    intro i g
    change push a d i < X.n
    unfold push; split <;> omega)
  rw [commute l] at j
  exact (b.packed.restrict na).cancel j l an
    (initial_slide (pre.restrict (Nat.le_succ _)) (fun e =>
      c.transport_anchor l pre gap dpos (fun t =>
        (shift_anchor h an t).trans (orig (Nat.lt_succ_self _)).symm) e))

/-- The commuting square gives both the endpoint and projection identities. -/
theorem commute_dn (l : f.Linear a) (d i : Nat) :
    pull a d (f.dn i) = f.dn (pull (f a) d i) :=
  congrArg (fun h : Stretch => h.dn i) (commute l d)

theorem commute_up (l : f.Linear a) (d i : Nat) :
    f (push a d i) = push (f a) d (f i) :=
  congrArg (fun h : Stretch => h.up i) (commute l d)

end OneY.Normalization.Table
