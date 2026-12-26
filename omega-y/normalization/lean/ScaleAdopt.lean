import ScaleDivision

/-!
The new first column controls all references at the cut. A risk in the divided suffix was already present in each earlier part of the last high branch.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
namespace Division
variable (d : Division A B a J x)
include d

theorem bound_at (v : B M a j) : M ≤ J := by
  have l := lt v
  rcases Nat.eq_or_lt_of_le (show a+1 ≤ j from l) with e|e
  · subst j;exact d.cap v
  by_cases z : B M a (a+1)
  · exact d.cap z
  obtain ⟨b,_,w,s,_⟩ := d.valid e (Nat.lt_succ_self _) v z
  omega

theorem support (z : Uses B (a+1) a M) : B M a (a+1) := by
  obtain ⟨_,_,v⟩ := z
  exact Table.lower d.link (loc v) (d.bound_at v)

theorem allows (o : Ordered A) (l : a < i) (u : i ≤ x) :
    Allows B A (a+1) i j := by
  rcases d.high.gap o l u with ⟨k,z,w⟩|⟨b,m,z⟩
  · intro k' b t h v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with e|e
    · subst b
      have := d.bound_at h
      exact False.elim (v (Table.lower z ((d.same.loc (Nat.lt_succ_self _)).mp (loc h)) (this.trans w.le)))
    exact ⟨a,k,e,z,fun _ w' => w.not_ge (d.bound_at w')⟩
  exact allows_touch z m B j

theorem accept (o : Ordered A) (h : Same F A i) (w : F.n = i+1)
    (s : Short A i F i i) (l : i ≤ x) : Accept B F (a+1) := by
  intro r t m v _ _
  rw [w] at v
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with e|e
  · subst r;exact (d.allows o m l).larger s m h.symm
  exact (d.allows o m (by omega)).change h e

theorem pull_risk (o : Ordered A) (v : a < j) (w : j ≤ x)
    (l : K.q ≤ a) (z : Risk B (a+1) K) : Risk A j K := by
  obtain ⟨t,q,u,p,s⟩ := z.at_start d.valid (Nat.lt_succ_of_le l)
  have y := d.high.1.earlier o v w
  refine ⟨j,Nat.le_refl _,?_⟩
  rcases s with e|e
  · subst t
    rcases l.eq_or_lt with b|b
    · rw [← b] at y
      obtain ⟨m,k,u',s',t'⟩ := y
      exact ⟨m,k,u',p.trans ((d.cap (b ▸ u)).trans_lt s'),t'⟩
    exact ⟨a,q,(d.same (Nat.lt_succ_self _)).mp ((d.earlier b).mp u),p,.inr y.path⟩
  have b' := (d.same e.lt).mp u
  rcases (Nat.le_of_lt_succ e.lt).eq_or_lt with e'|e'
  · subst t;exact ⟨a,q,b',p,.inr y.path⟩
  obtain ⟨_,v'⟩ := e
  exact ⟨t,q,b',p,.inr ((touch ((d.same (Nat.lt_succ_self _)).mp
    ((d.earlier e').mp v'))).trans y.path)⟩

end Division

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.pull_risk
