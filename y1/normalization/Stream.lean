import Rise

/-! # A failed scan produces a violated return inequality -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

theorem Same.match_col (v : Same A B n) (l : j < n) : Match A j B j j :=
  fun ⦃_ _ _⦄ _ => v l

theorem Same.extend (v : Same A B n) (t : Match A n B n n) : Same A B (n+1) := by
  intro k q i j l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
  · exact t.all
  exact v u

theorem first_difference (A B : Table) (n : Nat) :
    Same A B n ∨ ∃ j, j < n ∧ Same A B j ∧ (Short A j B j j ∨ Short B j A j j) := by
  induction n with
  | zero => exact .inl (fun ⦃_ _ _ _⦄ h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    rcases ih with h|⟨j,v,t,e⟩
    · rcases compare_cols A n B n n with e|e
      · exact .inl (h.extend e)
      exact .inr ⟨_,Nat.lt_succ_self _,h,e⟩
    exact .inr ⟨j,Nat.lt_succ_of_lt v,t,e⟩

theorem Short.change_right (v : Short A j B j j) (s : Same X B (j+1)) :
    Short A j X j j := by
  obtain ⟨i,k,q,l,b,c,h⟩ := v
  exact ⟨_,_,_,l,(s (Nat.lt_succ_self _)).mpr b,c,
    fun ⦃_ _ _⦄ u v => (h u v).trans (s (Nat.lt_succ_self _)).symm⟩

def Blocks (A : Table) (r m t : Nat) :=
  Excess A r m t ∧ ∃ G K q, Rise A G m K q r

theorem Rise.overshoot (h : Rise A G m K q r) (w : t < A.n) (l : m < t)
    (u : Slide Z Z r (m-r) (A.n+1)) (s : Same A Z t)
    (e : Short Z t A t t) : Blocks A r m t := by
  have v := h.peak.left
  have eq : t-(m-r)+(m-r) = t := by omega
  refine ⟨⟨m-r,t-(m-r),by omega,eq,Nat.sub_pos_of_lt v,by omega,
    Z,(u.restrict (by omega)).congr (s.symm.restrict (by omega)),?_,?_⟩,G,K,q,h⟩
  · rw [eq];exact s.symm
  · rwa [eq]

/-- If the scan from position m cannot reach A, it exposes a first
failed return whose seam occurs at or after m. -/
theorem Rise.failure (h : Rise A G m K q r) (o : Ordered A) (z : ¬ Comes A G) :
    ∃ b a t, m ≤ b ∧ Blocks A a b t := by
  suffices ∀ n i F k u v, A.n-i = n → Rise A F i k u v → ¬ Comes A F →
      ∃ b a t, i ≤ b ∧ Blocks A a b t from this _ _ _ _ _ _ rfl h z
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i F k u v e p c
    obtain ⟨Y,yo,w,t,step,desc⟩ := p.stream
    rcases first_difference A Y A.n with s|⟨j,b,common,d⟩
    · have d' := desc_prefix desc w
      have eq : Y.take A.n = A := take_eq s.symm w rfl
      rw [eq] at d'
      exact False.elim (c (.inr d'))
    have g : i < j := Nat.lt_of_not_ge fun l => d.elim
      (fun z' => z'.miss (t.symm.match_col (Nat.lt_succ_of_le l)))
      (fun z' => z'.miss (t.match_col (Nat.lt_succ_of_le l)))
    rcases d with d|d
    case inr => exact ⟨_,_,_,Nat.le_refl _,p.overshoot b g step common d⟩
    obtain ⟨C,k',u',v',p'⟩ := o.rise (by omega : 0 < j) b
    have a' := p'.below (((take_same Y (j+1)).restrict (Nat.le_succ _)).trans common.symm)
      (d.change_right (take_same _ _)) (yo.trim _) (Nat.min_eq_left (by omega))
    have r' := a'.trans (show Comes (Y.take (j+1)) F from .inr (desc_prefix desc (by omega)))
    obtain ⟨b',a'',j',u'',q'⟩ := ih (A.n-j) (by omega) j C _ _ _ rfl p'
      (fun x => c (x.trans r'))
    exact ⟨b',a'',j',Nat.le_trans (Nat.le_of_lt g) u'',q'⟩

theorem Regular.reached (w : Regular A) (o : Ordered A) (h : Rise A G m K q r) :
    Comes A G := by
  apply Classical.byContradiction
  intro c
  obtain ⟨_,_,_,_,⟨_,_,_,_,v⟩,_⟩ := h.failure o c
  exact w v

theorem Blocks.change (v : Blocks A r m t) (s : Same X A (t+1)) (w : t < X.n) :
    Blocks X r m t := by
  obtain ⟨b,G,K,q,h⟩ := v
  have g := b.start
  exact ⟨b.change s,G,K,q,h.change (s.restrict (by omega)) (by omega)⟩

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Regular.reached
