import ScaleRoof

/-!
Two rank inequalities in a common background, with an explicit list of needed cut conditions.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {d e : Nat} {f g : ℕ → ℕ}
namespace Scene
variable {P Q R : Scene d e}
variable {B Y : Table} {K : Addr}
/-- The facts common to backgrounds reached in either direction. -/
structure Window (P : Scene d e) (f : (ℕ → ℕ)) (B Y : Table) : Prop where
  lin : Linear f P.a
  left : Rebase P.lhs B f P.m
  right : Rebase P.rhs Y f P.m
  same : Same Y B (f P.a+1)
  refs : ∀ {X n}, Supports P X n → Within X B f P.a n
  rows : ∀ {K c}, Guard P K c → Clear B f K

theorem Walk.window (w : Walk P Q f) : Window P f Q.lhs Q.rhs :=
  ⟨w.maps.linear,w.maps.left,w.maps.right,by rw [w.maps.at_a];exact Q.rightS.trans Q.leftS.symm,
    fun t => t.within w Q.leftS,fun t => t.on w Q.leftS⟩

theorem Walk.reverse {R : Scene e d} (w : Walk P.swap R f) : Window P f R.rhs R.lhs :=
  ⟨w.maps.linear,w.maps.right,w.maps.left,by
    change Same R.lhs R.rhs (f P.swap.a+1)
    rw [w.maps.at_a]
    exact R.leftS.trans R.rightS.symm,
    fun t => t.swap.within w R.rightS,fun t => t.swap.on w R.rightS⟩

theorem compare_eq (P : Scene d e)
    (t : ∀ {f : (ℕ → ℕ)} {B Y : Table}, Window P f B Y → Y.rho = B.rho) :
    P.B.rho = P.A.rho := by
  apply le_antisymm
  · exact P.swap.compare fun ⦃_ _⦄ w => (t w.reverse).le
  · exact P.compare fun ⦃_ _⦄ w => (t w.window).ge

def Safe (P : Scene d e) (K : Addr) :=
  P.a < K.q ∨ ∃ c, Guard P K c

theorem Window.safe (w : Window P f B Y) (t : Safe P K) : Clear B f K :=
  t.elim (Clear.high w.left.mono w.lin) (fun ⟨_,u⟩ => w.rows u)

theorem Window.shield {F X : Table} {x y n : ℕ} {p : Peak F x K y}
    (w : Window P f B Y)
    (t : y = P.a → K.deg = 0 → X K P.a (P.a+n) → ¬ X K (P.a+n) (x+n) → Safe P K) :
    Shield p X P.a n B f :=
  fun e k u v => w.safe (t e k u v)

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.compare_eq
