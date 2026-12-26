import ScaleRise

/-!
A scan either reaches the input or produces a strict failure.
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
theorem first_difference (A B : Table) (n : Nat) :
    Same A B n ∨ ∃ j, j < n ∧ Same A B j ∧ (Short A j B j j ∨ Short B j A j j) := by
  induction n with
  | zero => exact .inl (fun ⦃_ _ _⦄ h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    rcases ih with h|⟨j,v,t,e⟩
    · rcases h.tri with e|e|e
      · exact .inr ⟨_,Nat.lt_succ_self _,h,.inl e⟩
      · exact .inl (h.column e)
      exact .inr ⟨_,Nat.lt_succ_self _,h,.inr e⟩
    exact .inr ⟨j,Nat.lt_succ_of_lt v,t,e⟩

def Blocks (A : Table) (r m t : Nat) :=
  Excess A r m t ∧ ∃ G P, Rise A G m P r

theorem Rise.overshoot (h : Rise A G m P r) (w : t < A.n) (l : m < t)
    (u : Slide Z Z r (m-r) (A.n+1)) (s : Same A Z t)
    (e : Short Z t A t t) : Blocks A r m t := by
  have v := h.peak.left
  have eq : t-(m-r)+(m-r) = t := by omega
  refine ⟨⟨m-r,t-(m-r),by omega,eq,Nat.sub_pos_of_lt v,by omega,
    Z,(u.restrict (by omega)).source (s.restrict (by omega)),?_,?_⟩,G,P,h⟩
  · rw [eq];exact s.symm
  · rwa [eq]

/-- If the scan from position m cannot reach A, it exposes a first
failed return whose seam occurs at or after m. -/
theorem Rise.failure (h : Rise A G m P r) (o : Ordered A) (z : ¬ Comes A G) :
    ∃ b a t, m ≤ b ∧ Blocks A a b t := by
  suffices ∀ n i F k v, A.n-i = n → Rise A F i k v → ¬ Comes A F →
      ∃ b a t, i ≤ b ∧ Blocks A a b t from this _ _ _ _ _ rfl h z
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i F k v e p c
    obtain ⟨Y,yo,w,t,step,desc⟩ := p.stream
    rcases first_difference A Y A.n with s|⟨j,b,common,d⟩
    · have d' := desc_prefix desc w
      have eq : Y.take A.n = A := take_eq s.symm w rfl
      rw [eq] at d'
      exact False.elim (c (.inr d'))
    have g : i < j := Nat.lt_of_not_ge fun l => d.elim
      (fun z' => z'.2 (t.symm.match_col (Nat.lt_succ_of_le l) _))
      (fun z' => z'.2 (t.match_col (Nat.lt_succ_of_le l) _))
    rcases d with d|d
    case inr => exact ⟨_,_,_,Nat.le_refl _,p.overshoot b g step common d⟩
    obtain ⟨C,k',v',p'⟩ := o.rise (by omega : 0 < j) b
    have a' := p'.below (((take_same Y (j+1)).restrict (Nat.le_succ _)).trans common.symm)
      (Short.change_right d (take_same _ _)) (yo.take _) (Nat.min_eq_left (by omega))
    have r' := a'.trans (show Comes (Y.take (j+1)) F from .inr (desc_prefix desc (by omega)))
    obtain ⟨b',a'',j',u'',q'⟩ := ih (A.n-j) (by omega) j C _ _ rfl p'
      (fun x => c (x.trans r'))
    exact ⟨b',a'',j',Nat.le_trans (Nat.le_of_lt g) u'',q'⟩

theorem Regular.reached (w : Regular A) (o : Ordered A) (h : Rise A G m P r) :
    Comes A G := by
  apply Classical.byContradiction
  intro c
  obtain ⟨_,_,_,_,⟨_,_,_,_,v⟩,_⟩ := h.failure o c
  exact w v

theorem Blocks.change (v : Blocks A r m t) (s : Same X A (t+1)) (w : t < X.n) :
    Blocks X r m t := by
  obtain ⟨b,G,P,h⟩ := v
  have g := b.start
  exact ⟨b.change s,G,P,h.change (s.restrict (by omega)) (by omega)⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Regular.reached
