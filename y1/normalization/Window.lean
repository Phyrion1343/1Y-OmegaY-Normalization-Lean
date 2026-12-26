import Walk
import Guard

/-! # Bidirectional suffix comparison with explicit row bounds -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A X B Y : Table} {r K c d e n : Nat} {f : Stretch}

namespace Scene

def swap (P : Scene d e) : Scene e d := ⟨P.S,P.B,P.A,P.a,P.right,P.left⟩
variable {P Q : Scene d e}

theorem Guard.swap (t : Guard P r K c) : Guard P.swap r K c :=
  ⟨t.before,t.common,fun a => (t.both a).symm⟩

/-- The old anchor admits every required row, possibly except for one
maximal row protected by a cut. -/
def Supports (P : Scene d e) (X : Table) (n : Nat) :=
  (∀ {k q}, Used P k q → X k q P.a (P.a+n)) ∨
  ∃ K r c, Guard P r K c ∧
    (∀ {k q}, Used P k q → X k q P.a (P.a+n) ∨ k = K ∧ q = r) ∧ ¬ Below P K r

theorem Supports.swap (t : Supports P X n) : Supports P.swap X n := by
  rcases t with a|⟨k,q,w,a,b,c⟩
  · exact .inl a
  · exact .inr ⟨k,q,w,a.swap,b,c⟩

theorem Supports.within (t : Supports P X n) (w : Walk P Q f) (s : Same A Q.S Q.m) :
    Within X A f P.a n := by
  rcases t with b|⟨_,_,_,a,b,c⟩
  · exact w.within b s
  · exact a.within w s b c

/-- The facts common to backgrounds reached in either direction. -/
structure Window (P : Scene d e) (f : Stretch) (B Y : Table) : Prop where
  lin : f.Linear P.a
  left : Rebase P.lhs B f P.m
  right : Rebase P.rhs Y f P.m
  same : Same Y B (f P.a+1)
  refs : ∀ {X n}, Supports P X n → Within X B f P.a n
  rows : ∀ {K r c}, Guard P r K c → Clear B f K r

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
    (t : ∀ {f : Stretch} {B Y : Table}, Window P f B Y → Y.rho = B.rho) :
    P.B.rho = P.A.rho := by
  apply le_antisymm
  · exact P.swap.compare fun ⦃_ _⦄ w => (t w.reverse).le
  · exact P.compare fun ⦃_ _⦄ w => (t w.window).ge

def Safe (P : Scene d e) (X : Table) (n K r : Nat) :=
  P.a < r ∨ (∃ c, Guard P r K c) ∨ (r = P.a ∧ ¬ X K r P.a (P.a+n))

theorem Window.safe (w : Window P f B Y) (gap : Within X B f P.a n)
    (t : Safe P X n K r) : Clear B f K r := by
  rcases t with h|⟨c,u⟩|⟨rfl,h⟩
  · exact clear_right _ w.lin h _
  · exact w.rows u
  intro q a b
  unfold Stop at b
  rw [a] at b
  rcases b with l|l
  · exact l
  exact False.elim (h (by have v := gap a (lt l) l;rw [a] at v;exact v))

end Scene

end OneY.Normalization.Table
