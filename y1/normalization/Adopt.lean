import Division

/-! # The new suffix has bounded references at its first column -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

namespace Division
variable (d : Division A B a H g x)
include d

theorem bound_at (v : B k q a j) : k < H ∨ k = H ∧ q ≤ g := by
  have l := lt v
  rcases Nat.eq_or_lt_of_le (show a+1 ≤ j from l) with e|e
  · subst j;exact d.cap v
  by_cases z : B k q a (a+1)
  · exact d.cap z
  obtain ⟨b,_,_,w,s,_⟩ := d.valid e (Nat.lt_succ_self _) v z
  omega

theorem support (z : Uses B (a+1) a k q) : B k q a (a+1) := by
  obtain ⟨_,_,v⟩ := z
  exact bit_below (Same.refl B (a+1)) (Nat.lt_succ_self a) v d.link (d.bound_at v)

theorem allows (o : Ordered A) (l : a < i) (u : i ≤ x) :
    Allows B A (a+1) i j := by
  rcases d.high.gap o l u with ⟨q,k,z,w⟩|⟨b,m,z⟩
  · intro k' q' b t h v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with e|e
    · subst b
      have := d.bound_at h
      exact False.elim (v (bit_below d.same (Nat.lt_succ_self _) h z (by omega)))
    exact ⟨a,k,q,e,z,fun _ w' => by have := d.bound_at w';omega⟩
  exact allows_touch z m B j

theorem accept (o : Ordered A) (h : Same F A i) (w : F.n = i+1)
    (s : Short A i F i i) (l : i ≤ x) : Accept B F (a+1) := by
  intro r t m v _ _
  rw [w] at v
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with e|e
  · subst r;exact (d.allows o m l).larger s m h.symm
  exact (d.allows o m (by omega)).change h e

theorem pull_risk (o : Ordered A) (v : a < j) (w : j ≤ x)
    (l : r ≤ a) (z : Risk B (a+1) r K) : Risk A j r K := by
  obtain ⟨t,q,u,s⟩ := z.at_start d.valid (Nat.lt_succ_of_le l)
  have y := d.high.1.earlier o v w
  refine ⟨j,Nat.le_refl _,?_⟩
  rcases s with e|e
  · subst t
    rcases Nat.eq_or_lt_of_le l with b|b
    · subst r
      have c := d.cap u
      obtain ⟨b,k,q,u',s',t'⟩ := y
      exact high_iff_tall.mpr ⟨b,k,q,u',.inl (by omega),t'⟩
    exact ⟨a,q,(d.same (Nat.lt_succ_self _)).mp ((d.earlier b).mp u),.inr y.path⟩
  have b' := (d.same e.lt).mp u
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e.lt) with e'|e'
  · subst t;exact ⟨a,q,b',.inr y.path⟩
  obtain ⟨_,_,v'⟩ := e
  exact ⟨t,q,b',.inr ((touch ((d.same (Nat.lt_succ_self _)).mp
    ((d.earlier e').mp v'))).trans y.path)⟩

end Division

end OneY.Normalization.Table
