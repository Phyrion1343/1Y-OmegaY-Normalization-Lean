import EndClass
import LocalGate
import Repetition
import ReplaceSat

/-! # The controller bound and the unretained part of the projection rule -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A G F X Y Z D : Table} {m K r a n x k q y i d j : Nat}

theorem Slice.exact_hit {p : Peak F x K r y} (h : Slice p X D Y a d)
    (t : X K (push a d r) (push a d y) (x+d)) :
    Slide F X a d (x+1) := by
  let f := Stretch.shift a d
  have u : Peak Y (x+d) K (push a d r) (push a d y) := by
    have z := h.ceil.peak (Stretch.shift_thin h.cut d) p
    rwa [h.fx] at z
  apply h.ceil.same (m:=x+d+1)
  · intro k q i b w
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with e|e
    · subst b
      rcases h.below with z|z
      · exact z.all.symm
      obtain ⟨v,m,s,l,bit,off,c⟩ := z
      rcases Nat.lt_trichotomy v (push a d y) with o|o|o
      · exact False.elim (off (u.fixed_left h.end' t bit o))
      · subst v
        have l' := u.high bit
        exact False.elim (off (bit_below h.end'.symm l bit t (by
          rcases Nat.eq_or_lt_of_le l'.1 with r'|r'
          · exact .inr ⟨r',l'.2.1 r'⟩
          · exact .inl r')))
      exact False.elim (off ((h.right o).mp ((h.interval.right o).mpr bit)))
    · exact h.end'.symm e
  · intro i l
    exact Nat.lt_succ_of_le (by
      have e := f.mono (Nat.le_of_lt_succ l)
      rwa [show f x = x+d from h.fx] at e)

/-- The projected word either pays for the original controller through
a strict descent, or the entire old branch is a virtual repetition. -/
def Powered (F X : Table) (a d : Nat) :=
  Controlled F X a d ∨
  (∃ m K r n Z, ∃ p : Peak F m K r a, F.n = m+1 ∧ X.n = F.n+d ∧
    Tiles p.down Z a m n ∧ Same X Z (a+d+1) ∧ a+d = border m a n ∧ Slide F X a d F.n)

namespace Mismatch
variable {p : Peak G m K r a}
local notation "L" => ((n+1)*(m-a))

theorem powered (h : Mismatch p X Z x n) (b : Touch p.down a m) (v : Local X G x)
    {u : Peak F x k q y} (t : Slice u X D Y a L) (s : Same F X x)
    (l : Short X x F x x) (o : Ordered F) :
    Powered F X a L := by
  have pre : Same X Z (a+L+1) := h.prior.symm.restrict (Nat.add_lt_add_right h.first _)
  have left := t.left
  have origin := h.origin
  have tiles := h.tiles.restrict (Nat.le_succ _)
  rcases v.reach s l o left with e|e
  · subst G
    have eq : m = x := by omega
    subst x
    obtain ⟨e₁,e₂,e₃⟩ := u.unique p
    subst k; subst q; subst y
    have low : ¬ X K r a (a+L) := by
      intro z
      exact ((p.right_iff (Nat.le_refl _)).mp ((h.seam (Nat.le_refl _)).mp z)).2 ⟨rfl,rfl,rfl⟩
    have hit := (t.hit (fun _ => low)).resolve_right (by
      rintro ⟨e',a',_⟩
      exact low (by rw [e'];exact a'))
    exact .inr ⟨_,_,_,_,_,p,left,by rw [t.width,left];omega,tiles,pre,h.border_eq,
      by rw [left];exact t.exact_hit hit⟩
  · obtain ⟨c,z,j',w⟩ := h.uses b u s l
    have l' := h.last
    have r' := Supply.of_desc (p:=u) e (by omega)
      ((s.trans (h.same.restrict h.last)).restrict j') left w
    exact .inl (r'.controlled p origin z (by omega)
      (by rw [h.width];have := h.first;omega) h.border_eq tiles pre)

end Mismatch

namespace Scene
variable {b e s z M : Nat} {P : Scene b e}
  {p : Peak P.lhs x K r y} {u : Peak P.rhs (x+d) M s z}

theorem Powered.repeat (t : ∃ m K r n Z, ∃ p : Peak P.lhs m K r P.a,
    P.lhs.n = m+1 ∧ P.rhs.n = P.lhs.n+d ∧ Tiles p.down Z P.a m n ∧
    Same P.rhs Z (P.a+d+1) ∧ P.a+d = border m P.a n ∧ Slide P.lhs P.rhs P.a d P.lhs.n)
    (h : Supports P P.rhs d) : P.B.rho = P.A.rho := by
  obtain ⟨_,_,_,_,_,p,w,n,l,g,m,b⟩ := t
  exact repetition p w n l g m h b

theorem exact_projection (t : Slice p P.rhs D Y P.a d) (power : Powered P.lhs P.rhs P.a d)
    (top : Supports P P.rhs d) (eq : u.down = D)
    (safe : y = P.a → P.rhs K r P.a (P.a+d) → ¬ P.rhs K r (P.a+d) (x+d) →
      Safe P P.rhs d K r) :
    P.B.rho = P.A.rho := by
  rcases power with power|power
  case inr => exact Powered.repeat power top
  obtain ⟨h,m⟩ := t.immediate u eq
  refine projection h power top ?_ t.pos
  rcases m with ⟨v,l,e'|⟨j',b'⟩⟩|⟨v,q',e',_,w,g⟩
  · exact .inr ⟨v,e',l⟩
  · exact .inl ⟨b'.imp_right (fun e => .inr e),.inl j'⟩
  · have z' := safe e' w g
    exact .inl ⟨z',by rw [← v,← q'];exact z'⟩

theorem cap_projection {v : Peak P.lhs x K r P.a} (t : Slice v P.rhs D Y P.a d)
    (power : Powered P.lhs P.rhs P.a d) (top : Supports P P.rhs d)
    (u : Peak P.rhs (x+d) M s z) (link : P.rhs K r P.a (P.a+d))
    (hit : P.rhs K r (P.a+d) (x+d)) (miss : ¬ u.down K r (P.a+d) (x+d))
    (proper : Proper P) (high : High P r K) :
    P.B.rho = P.A.rho := by
  rcases power with power|power
  · obtain ⟨sat,covered⟩ := t.saturated u link hit miss
    exact P.swap.saturated_equal sat power top.swap ⟨proper.2,proper.1⟩ high covered
  exact Powered.repeat power top

end Scene

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Mismatch.powered
#print axioms OneY.Normalization.Table.Scene.exact_projection
#print axioms OneY.Normalization.Table.Scene.cap_projection
