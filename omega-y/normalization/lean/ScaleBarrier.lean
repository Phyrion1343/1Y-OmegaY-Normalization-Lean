import ScaleCollapsedOrder

/-!
Strict separation after contraction. Follow a block of equal origins through each marked child.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Child.first (g : Child A d j) (t : Contains A j i) (v : Contains A x i)
    (l : d < x) : j ≤ x :=
  le_of_not_gt fun h => g.last l ((v.earlier t h.le).to_touch h)

theorem Mark.next_signal (h : Mark A d j J) (w : Ordered A) (y : Live A i)
    (t : Touch A j i) (b : A (P.tip d 0) d j) :
    TallAt A j (P.tip j 0) i ∧ ∃ z, Contains A z i ∧ A (P.tip j 0) j z := by
  have m := (h.grows.tall w t y).lower_key (h.at_renew b)
  refine ⟨m,?_⟩
  obtain ⟨z,k,u,r,v⟩ := m
  exact ⟨z,v,lower u (h.zero b) r.le⟩

theorem Barrier.beyond (h : Barrier A i K) (v : Tagged A o n) (w : Ordered A) (y : Live A i)
    (p : Contains A q i) (t : Contains A r i) (l : q ≤ r) (e : o q = o r)
    (b : ∃ j, Contains A j i ∧ A (P.tip q 0) q j) (u : P.tip q 0 < K) :
    P.tip r 0 < K := by
  suffices ∀ m q, r-q = m → Contains A q i → q ≤ r → o q = o r →
      (∃ j, Contains A j i ∧ A (P.tip q 0) q j) → P.tip q 0 < K → P.tip r 0 < K from
    this _ _ rfl p l e b u
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a a' g l' s b' t'
    rcases l'.eq_or_lt with rfl|l'
    · exact t'
    obtain ⟨j,c,f'⟩ := ((g.earlier t l'.le).to_touch l').child
    have p' := f'.trans t
    have f := (v (p'.live w y)).above c
    have a₀ := v.along w f' (t.live w y)
    have eq : o a = o j := le_antisymm f.1 (a₀.trans_eq s.symm)
    obtain ⟨J,k⟩ := f.2 eq
    obtain ⟨x,g',u'⟩ := b'
    have b₀ := c.height w (c.first p' g' (lt u')) u'
    have b₁ := k.at_renew b₀
    have r' := le_of_not_gt (h.avoids k p' b₀ t')
    rcases p' with rfl|t₀
    · have ji := t.le
      have ij := f'.le
      rw [le_antisymm ji ij]
      exact b₁.trans_lt (h.rises k)
    obtain ⟨p₀,p₁⟩ := k.next_signal w y t₀ b₀
    have t₁ := r'.lt_of_ne fun z => by
      have r₀ := h.quiet
      rw [← z] at r₀
      exact r₀ rfl p₀
    have a₁ := c.path.lt
    have a₂ := f'.le
    exact ih (r-j) (by omega) j rfl (.inr t₀) a₂ (eq.symm.trans s) p₁ t₁

theorem Barrier.strict (h : Barrier A i K) (v : Tagged A o n) (w : Ordered A) (y : Live A i)
    (p : Loc A i k) (t : k < K) : collapse A o i k < collapse A o i K := by
  obtain ⟨R,a⟩ := rounded_exists p o
  obtain ⟨U,b⟩ := rounded_exists h.loc o
  rw [a.result,b.result]
  apply (v.increasing w y).lt a.support b.support
  apply lt_of_lt_of_le _ b.up
  rcases a.shape with ⟨_,rfl⟩|⟨P,q,r,rfl,p',c,l,e,z,u,_⟩
  · exact t
  exact h.beyond v w y p' c.1 l.le e z (u.trans_lt t)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Barrier.strict
