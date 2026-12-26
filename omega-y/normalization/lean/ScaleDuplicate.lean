import ScaleTouch

/-!
Repeating a segment independently before a column returning to that segment preserves rank.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {S : Table} {K : Addr} {y : ℕ}
theorem Ins.zero (h : Ins A B m 0) : B = A := h.unique (.id h.size) h.same

theorem Ins.rho (h : Ins A B m d) : A.rho ≤ B.rho :=
  Into.le ⟨_,h.rebase.injects⟩

/-- In A there is an extra, independent copy of S[m,m+d). -/
def Duplicating (d : Nat) : Condition := fun S A _ m =>
  Same A S (m+d) ∧ Touch S m (m+d) ∧
  (m+d+1 < S.n ∨ ∃ K y, ∃ p : Peak S (m+d) K y, Touch p.down m (m+d))

theorem Duplicating.survives (s : Duplicating d S A B m) (w : S.n = x+1)
    (p : Peak S x K y) : Touch p.down m (m+d) := by
  have u := s.2.1
  have l := u.bound
  rcases Nat.eq_or_lt_of_le (by omega : m+d ≤ x) with eq|r
  · subst x
    rcases s.2.2 with t|⟨K',y',p',v⟩
    · omega
    · obtain ⟨rfl,rfl⟩ := p.unique p'
      exact v
  · exact u.change p.down_same r

theorem Duplicating.either (a : Ins S A m d) (b : Ins S B m 0)
    (s : Same A S (m+d)) (t : Touch S m (m+d)) :
    Easy (Related (Duplicating d) d 0) A B := by
  have l := t.bound
  rcases Nat.eq_or_lt_of_le (by omega : m+d+1 ≤ S.n) with w|w
  · rcases split_last S (m+d) with e|⟨K,y,p⟩
    · obtain ⟨k,h⟩ := t; exact False.elim (e h)
    by_cases u : Touch p.down m (m+d)
    · exact .inl ⟨S,m,a,b,s,t,.inr ⟨K,y,p,u⟩⟩
    have eq : m = y := by
      apply Classical.byContradiction
      intro z; exact u (p.survives t z)
    subst y
    obtain ⟨V,v,_⟩ := p.virtual_exists
    have r : A = V := a.unique (v.independent w.symm u)
      (s.trans ((v.start.restrict (Nat.le_succ _)).trans p.down_same).symm)
    exact .inr (by rw [r,b.zero,v.equal w.symm])
  · exact .inl ⟨S,m,a,b,s,t,.inl w⟩

theorem Duplicating.stable (d : Nat) : Stable (Duplicating d) d 0 where
  active := by
    intro S A B m s
    have := s.ok.2.1.bound; omega
  pop := by
    intro S A B m x s w z
    have t := s.ok.2.1
    have l := t.bound
    have h : m+d < x := by
      obtain ⟨k,a⟩ := t
      exact Nat.lt_of_le_of_ne (by omega) (fun e => z (e ▸ a))
    refine Duplicating.either (s.left.trim (by omega) (by omega)) (s.right.trim (by omega) (by omega))
      ?_ (t.change (take_same _ _) h)
    exact ((take_same _ _).restrict (by omega)).trans (s.ok.1.trans ((take_same _ _).symm.restrict (by omega)))
  lower := by
    intro S A B m x K y s w l p
    have := s.ok.2.1.bound
    refine Duplicating.either (s.left.down l p) (s.right.down l p) ?_ (s.ok.survives w p)
    exact ((s.left.peak l p).down_same.restrict (by omega)).trans
      (s.ok.1.trans (p.down_same.symm.restrict (by omega)))
  first := by
    intro S A B m x K y T X Y s w p a b l h t _ _
    have := s.ok.2.1.bound
    exact ⟨t.trans (s.ok.1.trans ((p.down_same.symm.restrict (by omega)).trans
      (h.symm.restrict (by omega)))),(s.ok.survives w p).change h (by omega),.inl (by omega)⟩
  second := by
    intro S A B m x K y T X Y s w p t f a b z c _ _
    have u := s.ok.2.1
    have l := u.bound
    have r : f (m+d) = f m+d := by rw [z.linear (by omega : m ≤ m+d)]; omega
    have l' := u.map z.injects
    rw [r] at l'
    refine ⟨?_,l',?_⟩
    · rw [← r]
      exact c.same_tail z a.same s.ok.1 (by omega)
    · rcases Nat.eq_or_lt_of_le (by omega : m+d ≤ x) with eq|g'
      · subst x
        have pp := z.peak (by omega : m ≤ m+d) p
        have e := (s.ok.survives w p).map (z.injects.both_down p pp rfl)
        right
        rw [← r]
        exact ⟨_,_,pp,e⟩
      · exact .inl (by rw [z.width,z.linear z.size]; omega)

/-- Independent repetition immediately before a block whose next column
returns to its first column preserves the full rank. -/
theorem duplicate (a : Ins S A m d) (s : Same A S (m+d)) (t : Touch S m (m+d)) :
    A.rho = S.rho := by
  refine le_antisymm ?_ a.rho
  exact (Duplicating.either a (.id a.size) s t).elim (Duplicating.stable d).preserved.compare id

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.duplicate
