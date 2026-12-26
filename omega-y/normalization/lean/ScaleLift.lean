import ScaleRebase

/-!
Extend an embedding after replacing the background, leaving all inserted columns fixed.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
theorem Rebase.transport (p : Rebase A B f m) (u : StrictMono s)
    (pre : Carries B C s (f m)) (d : Carries A C (s ∘ f) A.n) :
    Carries B C s B.n := by
  intro g i j l e
  induction j using Nat.strongRecOn generalizing i g with
  | ind j ih =>
    rcases lt_or_ge j (f m) with y|y
    · exact pre y e
    let b := m+(j-f m)
    have eq : f b = j := p.linear.back y
    have t := p.below (eq.trans_lt l)
    have r : Carries B C s (f b) := by
      rw [eq]
      exact fun ⦃_ _ _⦄ h v => ih _ h (h.trans l) v
    rw [← eq] at e ⊢
    obtain ⟨a,v,o⟩ := p.clean (Nat.le_add_right m _) e
    exact p.packed.square u t v o e r fun q => by rw [Addr.map_map]; exact d t q

theorem identity_carries (c : Same B C m) (y : ∀ i, i < m → s i = i) : Carries B C s m :=
  (show Carries B C id m from fun ⦃_ _ _⦄ l v => by simpa using (c l).mp v).change
    (fun _ l => (y _ l).symm)

namespace Rebase

def lifted (f s : ℕ → ℕ) (m i : Nat) :=
  if i < f m then i else s (m+(i-f m))

theorem lifted_image (p : Rebase A B f m) (pre : ∀ t, t < m → f t = s t) (j : Nat) :
    lifted f s m (f j) = s j := by
  unfold lifted
  split
  · rename_i l
    exact pre _ (p.mono.lt_iff_lt.mp l)
  rename_i l
  have v := p.mono.le_iff_le.mp (le_of_not_gt l)
  rw [p.linear v,show m+(f m+(j-m)-f m) = j by omega]

theorem lift_embedding (p : Rebase A B f m) (t : Injects A C s)
    (pre : ∀ i, i < m → f i = s i)
    (hi : ∀ j, m ≤ j → j < A.n → f m ≤ s j)
    (wide : f m ≤ C.n) (same : Same B C (f m)) :
    Injects B C (lifted f s m) := by
  have ok : ∀ i, f m ≤ i → i < B.n → m+(i-f m) < A.n :=
    fun i y l => p.below ((p.linear.back y).trans_lt l)
  have b : ∀ i, i < B.n → lifted f s m i < C.n := by
    intro i l
    unfold lifted
    split
    · omega
    exact t.bound (ok i (by omega) l)
  have inc : ∀ i j, i < j → j < B.n → lifted f s m i < lifted f s m j := by
    intro i j l w
    rcases lt_or_ge j (f m) with e|e
    · simp [lifted,e,l.trans e,l]
    have a := ok j e w
    simp only [lifted,if_neg e.not_gt]
    split
    · exact lt_of_lt_of_le (by assumption) (hi _ (Nat.le_add_right m _) a)
    exact t.inc (by omega) a
  refine ⟨fun l => b _ l,fun z y => inc _ _ z y,?_⟩
  let g := fun i => if i < B.n then lifted f s m i else C.n+i
  have u : StrictMono g := by
    intro i j l
    unfold g
    split_ifs with x y
    · exact inc i j l y
    · have := b i x; omega
    all_goals omega
  have v : ∀ i, i < B.n → g i = lifted f s m i := fun _ y => if_pos y
  apply Carries.change _ v
  apply p.transport u
  · apply identity_carries same
    intro i l
    rw [v i (l.trans_le p.before)]
    exact if_pos l
  apply t.maps.change
  intro i y
  rw [Function.comp_apply,v _ (p.inside y),p.lifted_image pre]

end Rebase

end Table

end OmegaY.Normalization.Scale
