import Window
import Pattern

/-! # Projection and splitting in the presence of untouched suffixes -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {B Y : Table} {r K c d e n x y z L s M t b : Nat} {f : Stretch}

namespace Scene

variable {P : Scene d e} {p : Peak P.lhs x K r y} {u : Peak P.rhs (x+n) L s z}

def PairSafe (P : Scene d e) (n K r y L s z : Nat) :=
  (Safe P P.rhs n K r ∧ Safe P P.rhs n L s) ∨
    (K = L ∧ r = s ∧ z = push P.a n y)

theorem Window.pair (w : Window P f B Y) (gap : Within P.rhs B f P.a n)
    (t : PairSafe P n K r y L s z) : PairRows B Y f P.a n K r y L s z := by
  rcases t with ⟨a,b⟩|j
  · exact .inl ⟨w.safe gap a,(w.safe gap b).same w.same w.lin⟩
  · exact .inr j

/-- The ordinary projection and ordinary split, with an arbitrary
untouched suffix satisfying only the stated bit conditions. -/
theorem projection (h : Pattern p u P.a) (ctrl : Controlled P.lhs P.rhs P.a n)
    (top : Supports P P.rhs n) (rows : PairSafe P n K r y L s z) (np : 0 < n) :
    P.B.rho = P.A.rho := by
  apply compare_eq
  intro f B Y w
  have gap := w.refs top
  exact h.equal_after ctrl w.left w.right w.lin w.same gap (w.pair gap rows) np

theorem split_ordinary {u : Peak P.rhs (x+1) L s z} (h : Pattern p u P.a) (top : Supports P P.rhs 1)
    (rows : PairSafe P 1 K r y L s z) (high : p.down M t P.a b)
    (weak : ¬ P.rhs M t P.a (P.a+1)) (cut : Touch P.lhs b x ∨ (b = x ∧ Touch p.down y x)) :
    P.B.rho = P.A.rho := by
  apply projection h _ top rows (by decide)
  have v := h.cut
  apply split_control p h.left h.pre.symm _ _ high weak cut
  · intro k q i l
    exact (u.down_same (Nat.succ_lt_succ v)).symm.trans
      ((shift_anchor h.lowered (by omega) l).trans
        ((p.down_same v).trans (h.pre (Nat.lt_succ_self _)).symm))
  · rw [h.right];omega

theorem Window.full (w : Window P f B Y) (top : Supports P P.rhs n)
    (np : 0 < n) (wide : P.rhs.n = P.lhs.n+n)
    (h : Slide P.lhs P.rhs P.a n P.lhs.n) :
    Slide B Y (f P.a) n B.n ∧ Y.n = B.n+n := by
  have l : P.a < P.lhs.n := w.left.size
  rw [w.left.width,w.right.width,wide,add_on w.lin (Nat.le_of_lt l)]
  exact ⟨Rebase.transport_slide h w.left w.right w.lin w.same (w.refs top) np l
    (Nat.le_refl _) (Nat.le_of_eq wide.symm) (P.rightS.trans P.leftS.symm),rfl⟩

theorem split_tall (q : Peak P.lhs x K r P.a) (end' : P.lhs.n = x+1)
    (top : Supports P P.rhs 1) (weak : ¬ P.rhs K r P.a (P.a+1))
    (wide : P.rhs.n = P.lhs.n+1) (h : Slide P.lhs P.rhs P.a 1 P.lhs.n) :
    P.B.rho = P.A.rho := by
  apply compare_eq
  intro f B Y w
  obtain ⟨b,j⟩ := w.full top (by decide) wide h
  have l : f P.a < B.n := w.left.inside (by rw [end'];exact Nat.lt_succ_of_lt q.left)
  apply split_high (w.left.peak q.left q) (w.left.end_eq q.left end') w.same.symm _ _ j b
  · intro k t i e
    exact (shift_anchor b l e).trans (w.same (Nat.lt_succ_self _)).symm
  · intro z
    apply weak
    have s := w.right.packed.image (k:=K) (q:=r) (i:=P.a)
      (by rw [wide,end'];have := q.left;omega : P.a+1 < P.rhs.n)
    rw [w.lin.succ (Nat.le_refl _)] at s
    exact s.mp z

end Scene

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Scene.projection
#print axioms OneY.Normalization.Table.Scene.split_ordinary
#print axioms OneY.Normalization.Table.Scene.split_tall
