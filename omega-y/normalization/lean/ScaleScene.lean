import ScalePairRows

/-!
Suffix comparison with two private intervals and a common map of their earlier columns.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)

variable {d e : Nat} {f g : (ℕ → ℕ)}

/-- S is the common table with both private intervals omitted. The cut is
immediately after its column a. The two private lengths d,e remain fixed. -/
structure Scene (d e : Nat) where
  S : Table
  A : Table
  B : Table
  a : Nat
  left : Ins S A (a+1) d
  right : Ins S B (a+1) e

namespace Scene
variable {P Q R : Scene d e}

def m (P : Scene d e) := P.a+1
def lhs (P : Scene d e) := P.A.take (P.m+d)
def rhs (P : Scene d e) := P.B.take (P.m+e)
theorem size (P : Scene d e) : P.m ≤ P.S.n := P.left.size
theorem wideL (P : Scene d e) : P.m+d ≤ P.A.n := by
  rw [P.left.width]; have := P.size; omega
theorem wideR (P : Scene d e) : P.m+e ≤ P.B.n := by
  rw [P.right.width]; have := P.size; omega
theorem lenL (P : Scene d e) : P.lhs.n = P.m+d := Nat.min_eq_left P.wideL
theorem lenR (P : Scene d e) : P.rhs.n = P.m+e := Nat.min_eq_left P.wideR
theorem leftS (P : Scene d e) : Same P.lhs P.S P.m :=
  ((take_same _ _).restrict (Nat.le_add_right _ _)).trans P.left.same
theorem rightS (P : Scene d e) : Same P.rhs P.S P.m :=
  ((take_same _ _).restrict (Nat.le_add_right _ _)).trans P.right.same

/-- All permitted moves at the first occurrence. -/
inductive Here (P Q : Scene d e) : Prop
  | shorter {x} (w : P.S.n = x+1) (l : P.m ≤ x) (eq : Q.S = P.S.take x)
  | seam {x K y} (w : P.S.n = x+1) (l : P.m ≤ x) (p : Peak P.S x K y)
      (eq : Q.S = p.down)
  | kept {x K y} (w : P.S.n = x+1) (l : P.m ≤ x) (p : Peak P.S x K y)
      (s : Same Q.S p.down (x+1)) (b : FirstMove p P.B Q.S P.m e)

/-- A single step can keep the slot or move to the second occurrence. -/
inductive Move (P Q : Scene d e) : (ℕ → ℕ) → Prop
  | here (eq : Q.a = P.a) (a : Same Q.A P.A (P.m+d)) (b : Same Q.B P.B (P.m+e))
      (h : Here P Q) : Move P Q id
  | there {x K y} (w : P.S.n = x+1) (l : P.m ≤ x) (p : Peak P.S x K y)
      (v : y < P.m)
      (eq : Q.a = twice y (x-y) P.m d P.a)
      (t : Rebase P.S Q.S (twice y (x-y) P.m d) P.m)
      (a : Rebase P.A Q.A (twice y (x-y) P.m d) P.m)
      (b : Rebase P.B Q.B (twice y (x-y) P.m d) P.m)
      (c : ∃ V, Virtual p V ∧ Ins V Q.S P.m d ∧ Same Q.S P.A (P.m+d)) :
      Move P Q (twice y (x-y) P.m d)

/-- Starting scene, current scene and composite map on their prefixes. -/
inductive Walk (P : Scene d e) : Scene d e → (ℕ → ℕ) → Prop
  | refl : Walk P P id
  | step {Q R : Scene d e} {f g : (ℕ → ℕ)} : Walk P Q f → Move Q R g → Walk P R (g ∘ f)

theorem linear_twice {x y a d : Nat} (l : a+1 ≤ x) (v : y < a+1) :
    Linear (twice y (x-y) (a+1) d) a := by
  have t : y ≤ a := Nat.le_of_lt_succ v
  apply ((linear_shift y (x-y)).sub t).comp
  apply (linear_shift (a+1) d).sub
  rw [push_right t]; omega

structure Mapped (P Q : Scene d e) (f : (ℕ → ℕ)) : Prop where
  at_a : f P.a = Q.a
  linear : Linear f P.a
  left : Rebase P.lhs Q.lhs f P.m
  right : Rebase P.rhs Q.rhs f P.m

theorem Mapped.at_m (h : Mapped P Q f) : f P.m = Q.m :=
  (h.linear.succ (Nat.le_refl _)).trans (congrArg Nat.succ h.at_a)

theorem Mapped.id (P : Scene d e) : Mapped P P id :=
  ⟨rfl,by intro i l; change i = P.a+(i-P.a);omega,
    .one (by rw [lenL];omega),.one (by rw [lenR];omega)⟩

theorem Mapped.comp (h : Mapped P Q f) (t : Mapped Q R g) : Mapped P R (g ∘ f) :=
  ⟨(congrArg g h.at_a).trans t.at_a,h.linear.comp (by rw [h.at_a];exact t.linear),
    h.left.comp (by rw [h.at_m];exact t.left),
    h.right.comp (by rw [h.at_m];exact t.right)⟩

theorem Move.maps (t : Move P Q f) : Mapped P Q f := by
  cases t with
  | here eq a b =>
    have l := (Mapped.id P).left
    have r := (Mapped.id P).right
    have em : Q.m = P.m := congrArg Nat.succ eq
    have x := Q.wideL
    have y := Q.wideR
    rw [em] at x y
    refine ⟨eq.symm,(Mapped.id P).linear,?_,?_⟩
    · unfold lhs; rw [em,a.cuts x P.wideL]; exact l
    · unfold rhs; rw [em,b.cuts y P.wideR]; exact r
  | @there x K y w l p v eq t a b =>
    let h := twice y (x-y) P.m d
    have g : Linear h P.a := linear_twice l v
    have s : Q.m = h P.m := (congrArg Nat.succ eq).trans (g.succ (Nat.le_refl _)).symm
    refine ⟨eq.symm,g,?_,?_⟩
    · unfold lhs; rw [s]; exact a.keep_cut d P.wideL
    · unfold rhs; rw [s]; exact b.keep_cut e P.wideR

theorem Walk.maps (h : Walk P Q f) : Mapped P Q f := by
  induction h with
  | refl => exact .id _
  | step _ t ih => exact ih.comp t.maps

end Scene

end Table

end OmegaY.Normalization.Scale
