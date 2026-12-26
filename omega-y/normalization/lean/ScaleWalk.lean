import ScaleScene

/-!
Comparison reduces to the private prefixes in the backgrounds that can actually occur.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)

variable {d e : Nat} {f : (ℕ → ℕ)}

namespace Scene

def During (P : Scene d e) : Condition := fun S A B m => m < S.n ∧
  ∃ a, m = a+1 ∧ ∃ (l : Ins S A (a+1) d) (r : Ins S B (a+1) e) (f : (ℕ → ℕ)),
    Walk P ⟨S,A,B,a,l,r⟩ f

variable {P Q : Scene d e}

theorem Walk.live (h : Walk P Q f) (l : Q.m < Q.S.n) :
    During P Q.S Q.A Q.B Q.m := ⟨l,Q.a,rfl,Q.left,Q.right,f,h⟩

def Ends (P : Scene d e) :=
  ∀ ⦃Q : Scene d e⦄ ⦃f : (ℕ → ℕ)⦄, Walk P Q f → Q.m = Q.S.n → Q.A.rho ≤ Q.B.rho

theorem Walk.either (h : Walk P Q f) (u : Ends P) :
    Easy (Related (During P) d e) Q.A Q.B := by
  rcases Nat.eq_or_lt_of_le Q.size with l|l
  · exact .inr (u h l)
  · exact .inl ⟨_,_,Q.left,Q.right,h.live l⟩

theorem Ends.stable (u : Ends P) : Stable (During P) d e where
  active s := s.ok.1
  pop := by
    intro S A B m x j w _
    obtain ⟨l,a,rfl,h,t,f,g⟩ := j.ok
    have b : a+1 ≤ x := by omega
    let R : Scene d e := ⟨S.take x,A.take (x+d),B.take (x+e),a,h.trim b (by omega),
      t.trim b (by omega)⟩
    have v : Walk P R (id ∘ f) := .step g
      (.here rfl ((take_same _ _).restrict (Nat.add_le_add_right b _))
        ((take_same _ _).restrict (Nat.add_le_add_right b _)) (.shorter w b rfl))
    exact v.either u
  lower := by
    intro S A B m x K y j w l p
    obtain ⟨_,a,rfl,h,t,f,g⟩ := j.ok
    let R : Scene d e := ⟨p.down,(h.peak l p).down,(t.peak l p).down,a,h.down l p,t.down l p⟩
    have v : Walk P R (id ∘ f) := .step g
      (.here rfl ((h.peak l p).down_same.restrict (Nat.add_le_add_right l _))
        ((t.peak l p).down_same.restrict (Nat.add_le_add_right l _)) (.seam w l p rfl))
    exact v.either u
  first := by
    intro S A B m x K y T X Y j w p a b sz s ax by' mov
    obtain ⟨l,c,rfl,h,t,f,g⟩ := j.ok
    exact ⟨by omega,c,rfl,a,b,_,.step g
      (.here rfl ax by' (.kept w (by change c+1 ≤ x; omega) p s mov))⟩
  second := by
    intro S A B m x K y T X Y j w p y' G a b z h' t' v
    obtain ⟨l,c,rfl,h,t,f,g⟩ := j.ok
    have k : c+1 ≤ x := by omega
    have lin : Linear G c := linear_twice k y'
    have m' : G (c+1) = G c+1 := lin.succ (Nat.le_refl _)
    refine ⟨z.inside l,G c,m',by rw [← m']; exact a,by rw [← m'];exact b,G ∘ f,?_⟩
    exact .step g (.there w k p y' rfl z h' t' v)

theorem Ends.compare (u : Ends P) : P.A.rho ≤ P.B.rho :=
  (Walk.either (.refl (P:=P)) u).elim u.stable.preserved.compare id

/-- One can check just the two prefixes at every reachable background. -/
theorem compare (P : Scene d e)
    (u : ∀ ⦃Q : Scene d e⦄ ⦃f : (ℕ → ℕ)⦄, Walk P Q f → Q.lhs.rho ≤ Q.rhs.rho) :
    P.A.rho ≤ P.B.rho := by
  apply Ends.compare
  intro Q f p l
  have t := u p
  unfold lhs rhs at t
  rw [take_long (by rw [Q.left.width,l]),
    take_long (by rw [Q.right.width,l])] at t
  exact t

end Scene

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.compare
