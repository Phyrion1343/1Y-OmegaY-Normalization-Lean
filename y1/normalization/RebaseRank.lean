import TableRank
import RebaseStep

/-!
# Comparison (8): strict descent survives a change of background
-/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B C D X Y : Table} {m : Nat} {f : Stretch}

theorem Same.le (s : Same X A m) (x : m ≤ X.n) (a : A.n = m) : A.rho ≤ X.rho := by
  rw [← take_eq s x a]; exact take_le _ _

namespace Rebase

theorem orig (h : Rebase A B f m) (c : Rebase X Y f m)
    (s : Same Y B (f m)) : Same X A m := by
  intro k q i j e
  exact (c.packed.image (Nat.lt_of_lt_of_le e c.size)).symm.trans
    ((s (f.strict e)).trans (h.packed.image (Nat.lt_of_lt_of_le e h.size)))

theorem change (h : Rebase A B f m) (u : m ≤ X.n) (e : Same X A m) :
    ∃ Y, Rebase X Y f m ∧ Same Y B (f m) :=
  build h.before ((h.packed.restrict h.size).congr e.symm) h.linear u

theorem strict_step (h : Rebase A B f m) (a : Goes X A)
    (c : Rebase X Y f m) (s : Same Y B (f m)) : Y.rho < B.rho := by
  rcases Nat.eq_or_lt_of_le h.size with w|l
  · exact False.elim (not_le.mpr (step_lt a) ((h.orig c s).le c.size w.symm))
  obtain ⟨D,b,u⟩ := h.covers l a c s
  exact lt_of_le_of_lt u.le (step_lt b)

theorem strict (h : Rebase A B f m) (a : Desc X A)
    (c : Rebase X Y f m) (s : Same Y B (f m)) : Y.rho < B.rho := by
  induction a generalizing B with
  | single e => exact h.strict_step e c s
  | @tail U A t e ih =>
    have l : m < A.n := by
      rcases Nat.eq_or_lt_of_le h.size with w|l
      · exact False.elim (not_le.mpr (desc_lt (.tail t e)) ((h.orig c s).le c.size w.symm))
      · exact l
    obtain ⟨u,r⟩ := e.start l
    obtain ⟨D,g,v⟩ := h.change u r
    exact lt_trans (ih g (s.trans v.symm)) (h.strict_step e g v)

end Rebase
end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Rebase.strict
