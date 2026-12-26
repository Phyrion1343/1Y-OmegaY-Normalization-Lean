import LowRaise

/-! # The low-return lower bound under active background changes -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {x a d K r : Nat} {f : Stretch}

local notation "H" => Stretch.shift a d
local notation "J" => Stretch.shift (f a) d

theorem LowCover.after {p : Peak A x K r a} (t : LowCover p X d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (lin : f.Linear a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d)
    (row : Clear B f K r) :
    LowCover (b.peak p.left p) Y d := by
  have ax := p.left
  have pos := lt t.link
  have z := Rebase.transport_slide t.slide b c lin pre gap (by omega) ax
    (Nat.le_of_lt (bound p.bit)) (Nat.le_of_lt (bound t.hit)) t.before
  have eq := add_on lin (Nat.le_of_lt ax) d
  refine ⟨pre,z,?_,?_,?_⟩
  · rw [← add_on lin (Nat.le_refl _) d]
    exact c.injects.apply t.link
  · rw [← eq]
    exact c.injects.apply t.hit
  intro k q i l h
  obtain ⟨v,u⟩ := ((b.peak ax p).right_iff l).mp h
  obtain ⟨ad,w⟩ := (b.rel ax).mp v
  have ai : a ≤ f.dn i := f.reflects (Nat.le_trans l (f.infl i))
  have o : p.down k (f.dn q) (f.dn i) x := by
    refine (p.right_iff ai).mpr ⟨w,?_⟩
    rintro ⟨e',rfl,g⟩
    exact u ⟨Nat.le_antisymm (f.adj.mp (Nat.le_of_eq e')) l,rfl,row g ad.1⟩
  rw [← eq]
  exact carry_after b c lin ax z v (t.image ai o)

theorem Scene.low_covered {m n : Nat} {P : Scene m n} {p : Peak P.lhs x K r P.a}
    (t : LowCover p P.rhs d) (w : P.lhs.n = x+1)
    (top : P.Supports P.rhs d) (safe : P.Safe P.rhs d K r) :
    P.A.rho ≤ P.B.rho := by
  apply P.compare
  intro Q f v
  have h := v.window
  have g := h.refs top
  exact (t.after h.left h.right h.lin h.same g (h.safe g safe)).le (h.left.end_eq p.left w)

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Scene.low_covered
