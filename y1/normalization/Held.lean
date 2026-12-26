import Stability

/-! # Every later probe keeps an earlier unused slot intact -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S : Table} {x y m K g d : Nat}

/-- All probes of a positive table have the original prefix before its
last column. The lowered seam, too, is shared (including probe zero). -/
theorem Peak.probes (p : Peak A x K g y) (w : A.n = x+1) (n : Nat) :
    x < (A.probe n).n ∧ Same (A.probe n) p.down (x+1) := by
  induction n generalizing A x K g y with
  | zero =>
    obtain ⟨V,v⟩ := p.virtual_exists
    rw [probe,(Opened.copy w p v).eq.1]
    exact ⟨Nat.lt_succ_self _,Same.refl _ _⟩
  | succ n ih =>
    obtain ⟨V,v⟩ := p.virtual_exists
    rw [probe,(Opened.copy w p v).eq.2]
    obtain ⟨l,s⟩ := ih v.peak v.last
    exact ⟨Nat.lt_trans v.old_end l,(s.restrict (Nat.succ_le_succ (Nat.le_of_lt v.old_end))).trans
      ((v.peak.down_same.restrict v.old_end).trans v.start)⟩

theorem Ins.probes (a : Ins S A m d) (w : S.n = x+1) (p : Peak S x K g y)
    (l : m ≤ y) (n : Nat) :
    Ins (S.probe n) (A.probe n) m d ∧ Same (A.probe n) A (m+d) := by
  induction n generalizing S A x K g y with
  | zero =>
    have lx : m ≤ x := Nat.le_trans l (Nat.le_of_lt p.left)
    have aw : A.n = x+d+1 := by rw [a.width,w]; omega
    obtain ⟨V,v⟩ := p.virtual_exists
    obtain ⟨W,u⟩ := (a.peak lx p).virtual_exists
    rw [probe,probe,(Opened.copy w p v).eq.1,(Opened.copy aw _ u).eq.1]
    exact ⟨a.down lx p,(a.peak lx p).down_same.restrict (by omega)⟩
  | succ n ih =>
    have lx : m ≤ x := Nat.le_trans l (Nat.le_of_lt p.left)
    have aw : A.n = x+d+1 := by rw [a.width,w]; omega
    obtain ⟨W,u⟩ := (a.peak lx p).virtual_exists
    obtain ⟨V,v,g⟩ := a.inside_virtual lx p u l
    rw [probe,probe,(Opened.copy w p v).eq.2,(Opened.copy aw _ u).eq.2]
    obtain ⟨r,s⟩ := ih g v.last v.peak (by rw [v.first]; exact lx)
    exact ⟨r,s.trans ((u.start.restrict (by omega)).trans
      ((a.peak lx p).down_same.restrict (by omega)))⟩

end OneY.Normalization.Table
