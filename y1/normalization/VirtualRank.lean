import TableRank
import Virtual

/-! # A virtual copy preserves the entire ordinal rank -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B X V T : Table} {K g y x n : Nat} {p : Peak A x K g y}

theorem Peak.at_end (p : Peak A x K g y) (w : A.n = x+1) (e : Goes X A) :
    ∃ n B, Tiles p.down B y x n ∧ X.n = border x y n ∧ Same X B (border x y n) := by
  cases e with
  | @pop _ i r b =>
    have t : i = x := by omega
    subst i
    exact False.elim (b p.bit)
  | @copy _ C u l r i n w' p' g' v =>
    have t : u = x := by omega
    subst u
    obtain ⟨rfl,rfl,rfl⟩ := p.unique p'
    exact ⟨n,C,g',Nat.min_eq_left v,take_same _ _⟩

theorem Tiles.step (p : Peak A x K g y) (w : A.n = x+1) (b : Tiles p.down B y x n)
    (l : X.n = border x y n) (e : Same X B (border x y n)) : Goes X A := by
  obtain ⟨U,h,v,C,c,t⟩ := p.move w n
  have eq := (e.trans (((b.agree c p.left).restrict (Nat.le_succ _)).trans t.symm)).eq l v
  exact eq.symm ▸ h

namespace Virtual
theorem shift_step (v : Virtual p V) (w : A.n = x+1) (e : Goes X V) : Goes X A := by
  obtain ⟨n,B,t,l,a⟩ := v.peak.at_end v.last e
  rw [v.border_eq] at l a
  exact Tiles.step p w (v.shift t) l a

theorem all_steps (v : Virtual p V) (w : A.n = x+1) (e : Goes X A) :
    X = V.take x ∨ Goes X V := by
  obtain ⟨n,B,t,l,a⟩ := p.at_end w e
  cases n with
  | zero =>
    left
    simp only [border,Nat.zero_mul,Nat.add_zero] at l a
    exact (take_eq ((v.start.trans t.start.symm).restrict (Nat.le_succ _)
      |>.trans a.symm) (by rw [v.width]; omega) l).symm
  | succ n =>
    right
    obtain ⟨C,b,_⟩ := v.peak.build n
    have le := v.border_eq n
    have eq := (t.agree (v.shift b) p.left).restrict (Nat.le_succ _)
    exact Tiles.step v.peak v.last b (l.trans le.symm) (by rw [le]; exact a.trans eq)

theorem equal (v : Virtual p V) (w : A.n = x+1) : V.rho = A.rho := by
  apply le_antisymm
  · apply le_of_children
    intro T e
    exact step_lt (v.shift_step w e)
  · apply le_of_children
    intro T e
    rcases v.all_steps w e with rfl|t
    · exact desc_lt (desc_take (by rw [v.width]; omega))
    · exact step_lt t

end Virtual
end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Virtual.equal
