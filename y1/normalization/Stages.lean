import LowAfter
import ShiftCover
import Retained

/-! # The two successive comparisons for a retained branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {d e x y K r a n : Nat} {X B Y : Table} {f : Stretch}

namespace Scene
variable {P : Scene d e}

/-- The old prefix is either used as is or passed through a split.
Only the cut column needs a separate row check. -/
def Stage (P : Scene d e) (X : Table) :=
  P.m ≤ X.n ∧ Same X P.lhs P.m ∧
    (X = P.rhs ∨ (ShiftCover X P.rhs P.a 1 ∧ Supports P P.rhs 1))

theorem Window.stage (h : Window P f B Y) (t : Stage P X) :
    ∃ U, Rebase X U f P.m ∧ Same U B (f P.m) ∧ U.rho ≤ Y.rho := by
  obtain ⟨l,v,rfl|⟨c,a'⟩⟩ := t
  · exact ⟨Y,h.right,by rw [show f P.m = f P.a+1 from h.lin.succ (Nat.le_refl _)]; exact h.same,le_rfl⟩
  obtain ⟨U,b,u⟩ := h.left.change l v
  have eq : f P.m = f P.a+1 := h.lin.succ (Nat.le_refl _)
  refine ⟨U,b,u,Into.le ⟨_,c.after b h.right h.lin ?_ ?_ ?_ (by decide)⟩⟩
  · rw [eq] at u; exact h.same.trans u.symm
  · exact P.rightS.trans (P.leftS.symm.trans v.symm)
  · intro k q i g j z
    exact h.refs a' g j ((u (by omega)).mp z)

/-- When the split precedes the projection anchor, this anchor has a
singleton group. Otherwise the regular support hypothesis suffices. -/
def Admissible (P : Scene d e) (X : Table) (a n : Nat) :=
  P.a < a ∨ (a = P.a ∧ Supports P X n)

theorem Admissible.cut (t : Admissible P X a n) : P.m ≤ a+1 := by
  unfold m
  rcases t with l|⟨rfl,_⟩ <;> omega

theorem Admissible.gap (t : Admissible P X a n) (h : Window P f B Y) :
    Within X B f a n := by
  rcases t with l|⟨rfl,s⟩
  · intro k q i g j _
    exact False.elim (Nat.ne_of_lt (h.lin.thin l j) g)
  · exact h.refs s

theorem via (t : Stage P X) (g : Admissible P X a n) (s : Same X P.lhs (a+1))
    (l : a < P.lhs.n) (v : a < X.n)
    (proof : ∀ {B U Y f}, Window P f B Y → Rebase P.lhs B f (a+1) →
      Rebase X U f (a+1) → f.Linear a → Same U B (f a+1) → Within X B f a n →
      B.rho ≤ U.rho) : P.A.rho ≤ P.B.rho := by
  apply P.compare
  intro Q f w
  obtain ⟨U,b,u,z⟩ := w.window.stage t
  have r : P.a ≤ a := Nat.le_of_succ_le_succ g.cut
  have e := b.same_tail w.maps.left u s g.cut
  rw [w.maps.linear.succ r] at e
  exact le_trans (proof w.window (w.maps.left.later g.cut l)
    (b.later g.cut v) (w.maps.linear.sub r) e (g.gap w.window)) z

theorem via_proxy {p : Peak P.lhs x K r y} (t : Stage P X) (g : Admissible P X a n)
    (s : Same X P.lhs (a+1)) (c : Covered p X a n) (pos : 0 < n) :
    P.A.rho ≤ P.B.rho :=
  via t g s (by have := c.cut; rw [c.width];omega)
    (by have := c.cut; have := c.right; omega)
    (fun _ b u lin h gap => c.after b u lin h s gap pos)

theorem via_low {p : Peak P.lhs x K r a} (t : Stage P X) (g : Admissible P X a n)
    (c : LowCover p X n) (w : P.lhs.n = x+1)
    (row : ∃ R j, Supports P R j ∧ Safe P R j K r) :
    P.A.rho ≤ P.B.rho := by
  refine via t g c.before (by rw [w];exact Nat.lt_succ_of_lt p.left)
    (Nat.lt_trans (lt c.link) (bound c.link)) ?_
  intro B U Y f z b u lin h gap
  obtain ⟨R,j,top,y'⟩ := row
  exact (c.after b u lin h gap (z.safe (z.refs top) y')).le (b.end_eq p.left w)

end Scene

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Scene.via_proxy
#print axioms OneY.Normalization.Table.Scene.via_low
