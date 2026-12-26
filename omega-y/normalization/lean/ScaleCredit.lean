import ScaleLowerAfter

/-!
An independent copy of a retained branch, possibly lowered, can be used for a prefix comparison.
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
theorem Ins.adjacent (h : Ins S T m d) (t : Ins T U (m+d) e) :
    Ins S U m (d+e) := by
  refine ⟨h.size,by rw [t.width,h.width];omega,?_,?_⟩
  · intro k i j _
    rw [show push m (d+e) = push (m+d) e ∘ push m d from (push_comp _ _ _).symm,
      ← Addr.map_map,Function.comp_apply,Function.comp_apply,t.rel,h.rel]
  · intro k i j l r w u
    rcases Nat.lt_or_ge i (m+d) with a|a
    · rw [show j = push (m+d) e (j-e) by rw [push_right (by omega : m+d ≤ j-e)]; omega] at u
      exact h.free l a (by omega) ((t.early_bit a).mp u)
    exact t.free a (by omega) (by omega) u

/-- An independent copy of the part of Z after the cut can be inserted
in front of the remaining branch without increasing its rank. -/
def Credit (T Z : Table) (m : Nat) : Prop :=
  ∃ U d, Ins T U m d ∧ Z.n = m+d ∧ U.take (m+d) = Z ∧ U.rho ≤ T.rho

namespace Credit

theorem copy (w : m+d ≤ T.n) (t : Touch T m (m+d)) : Credit T (T.take (m+d)) m := by
  obtain ⟨U,a,s⟩ := Ins.build (Same.refl T m) (d:=d) w (by omega)
  exact ⟨U,d,a,Nat.min_eq_left w,s.cuts (by rw [a.width];omega) w,le_of_eq (duplicate a s t)⟩

theorem branch (w : x < T.n) (p : Peak (T.take (x+1)) x K y)
    (t : Touch p.down m x) (s : Same Z T m) (l : m ≤ Z.n)
    (u : Desc Z (T.take (x+1))) : Credit T Z m := by
  have v := t.lt
  have e : m+(Z.n-m) = Z.n := by omega
  obtain ⟨U,a,h⟩ := Ins.build s (d:=Z.n-m) (by omega) (by omega)
  have eq := take_eq h (by rw [a.width];omega) e.symm
  exact ⟨U,_,a,e.symm,eq,le_of_eq (sibling a w p (.inl ⟨by rw [eq];exact u,t⟩))⟩

theorem lowered (w : x < T.n) (p : Peak (T.take (x+1)) x K y)
    (t : Touch p.down m x) : Credit T p.down m := by
  have l := t.lt
  exact branch w p t ((p.down_same.restrict (by omega)).trans
    ((take_same _ _).restrict (by omega))) (by rw [p.down_n];omega) (p.desc (Nat.min_eq_left w))

/-- Cancel a temporary insertion to the right of the cut. -/
theorem cancel (h : Credit U Z m) (i : Ins T U b e) (l : m ≤ b)
    (v : U.rho ≤ T.rho) : Credit T Z m := by
  obtain ⟨W,d,a,n,r,s⟩ := h
  obtain ⟨N,c,j⟩ := a.flip i l
  have z := c.size
  have z' := a.size
  refine ⟨N,d,c,n,?_,le_trans j.rho (le_trans s v)⟩
  rw [← r]
  exact ((j.same.symm).restrict (by omega)).cuts
    (by rw [c.width];omega) (by rw [a.width];omega)

/-- Repeat through the first column following a temporary independent
block, then remove the second occurrence of that temporary block. -/
theorem extra (i : Ins T U b e) (l : m ≤ b) (v : U.rho ≤ T.rho)
    (t : Touch U m (b+e+1)) : Credit T (U.take (b+e+1)) m := by
  have z := t.bound
  have h : m+(b+e+1-m) = b+e+1 := by omega
  have a := copy (T:=U) (m:=m) (d:=b+e+1-m) (by omega) (by rw [h]; exact t)
  rw [h] at a
  exact a.cancel i l v

/-- S is the table without either private prefix, T the original branch
and A the proposed replacement. The inserted prefix Z is only a witness. -/
theorem retain (h : Credit T Z (m+1+b)) (i : Ins S T (m+1) b) (j : Ins S A (m+1) d)
    (upper : Uniform (T.take (m+1+b)) (A.take (m+1+d)) (m+1))
    (lower : ∀ ⦃e⦄ (P : Scene d e), P.S = S → P.a = m → P.A = A → P.rhs = Z →
      P.A.rho ≤ P.B.rho) :
    A.rho = T.rho := by
  obtain ⟨U,e,a,n,r,s⟩ := h
  let P : Scene d (b+e) := ⟨S,A,U,m,j,i.adjacent a⟩
  have hz : P.rhs = Z := by change U.take (m+1+(b+e)) = Z; rwa [← Nat.add_assoc]
  exact le_antisymm (le_trans (lower P rfl rfl rfl hz) s)
    (context (r:=0) i j i.size upper)

end Credit

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Credit.retain
