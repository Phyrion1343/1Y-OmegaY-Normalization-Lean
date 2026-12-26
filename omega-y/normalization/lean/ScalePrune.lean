import ScaleAlert

/-!
Pruning a complete branch: a common construction and the theorem for exact deletion.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
def Protected (A T : Table) (b x a d : ℕ) (K : Addr) (y : ℕ) :=
  y = a → K.deg = 0 → T K a (a+d) → ¬ T K (a+d) (x+d) → ¬ Risk A b K

theorem Scene.erased_exact {P : Scene n b} (u : Peak X (x+d) L z)
    {p : Peak F x K y} (h : Slice p X D Y a d)
    (power : Powered F X a d) (hit : Touch X a (a+d))
    (eq : u.down = D) (guard : Protected P.B X (x+d+1) x a d K y)
    (f : F = P.lhs) (s : X = P.rhs) (v : a = P.a) (o : Proper P)
    (t : Secured P.S X (a+1) a d) : P.A.rho = P.B.rho := by
  subst F;subst X;subst a
  have w : P.a+1+b = x+d+1 := P.lenR.symm.trans h.width
  symm
  refine exact_projection (u:=u) h power hit rfl rfl (o.secure t) eq ?_
  rintro rfl d' c m
  apply o.safe (valid p.bit) (pos p.bit)
  intro a'
  have z' := (P.right.risk (Nat.lt_succ_of_le p.root_le)).mp a'
  rw [w] at z'
  exact guard rfl d' c m z'

theorem erase_using {p : Peak F x K y} (h : Slice p X D Y a d)
    (o : Ordered A) (s : A.take (x+d+1) = X) (f : Ordered F) (old : Same F X x)
    (adv : Short X x F x x) (t : Secured A X (x+d+1) a d)
    (free : Free A (a+1) (x+d-a))
    (cmp : ∀ {P : Scene (F.n-(a+1)) (x+d-a)}, P.B = A → F = P.lhs → X = P.rhs →
      a = P.a → P.Proper → Secured P.S X (a+1) a d → P.A.rho = P.B.rho) :
    ∃ S W, Ins S A (a+1) (x+d-a) ∧ Paste S F W (a+1) ∧ Change A W x := by
  have l := h.cut
  have w : x+d+1 ≤ A.n := by have z' := h.width;rw [← s,take_n] at z';omega
  have xs : Same X A (x+d+1) := by rw [← s];exact take_same _ _
  have same := old.trans (xs.restrict (by omega))
  have high := (xs.restrict (by omega : x+1 ≤ x+d+1)).short adv
  obtain ⟨S,i⟩ := free.omit (by omega)
  obtain ⟨W,j'⟩ := Paste.build ((same.restrict l).trans i.same) (by rw [h.left];omega) i.size
  have ordered := j'.project i l o f h.left same high (.inl (by omega))
  obtain ⟨v,v'⟩ := j'.advance same high h.left
  refine ⟨S,W,i,j',ordered,v,v',?_⟩
  let P : Scene (F.n-(a+1)) (x+d-a) := ⟨S,W,A,a,j'.ins,i⟩
  have eq : a+1+(x+d-a) = x+d+1 := by omega
  have p' : X = P.rhs := by change X = A.take (a+1+(x+d-a));rw [eq,s]
  rw [← eq] at t
  exact cmp (P:=P) rfl j'.prefix.symm p' rfl ⟨ordered,o⟩ (t.omit i)

end Table

end OmegaY.Normalization.Scale
