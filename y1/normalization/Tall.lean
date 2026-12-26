import Risk

/-! # The end of a high branch in the suffix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A S X F G T : Table} {m K r t k q i j a d u n y w x b : Nat}

/-- The high initial segment of the bottom subtree at a, with
threshold the row (K,r). The segment includes the entire last branch,
even if the last column itself has dropped below the threshold. -/
def TallAt (A : Table) (a K r j : Nat) :=
  ∃ i k q, A k q a i ∧ (K < k ∨ K = k ∧ r < q) ∧ Contains A i j

def Tall (A : Table) (t a K r : Nat) := ∃ j, t ≤ j ∧ TallAt A a K r j

def EndAt (A : Table) (a K r j : Nat) :=
  TallAt A a K r j ∧ ¬ Tall A (j+1) a K r

theorem TallAt.path (h : TallAt A a K r j) : Touch A a j := by
  obtain ⟨_,_,_,v,_,rfl|w⟩ := h
  · exact touch v
  exact (touch v).trans w

theorem TallAt.trans (h : TallAt A a K r j) (t : Contains A j x) : TallAt A a K r x := by
  obtain ⟨_,_,_,v,g,u⟩ := h
  exact ⟨_,_,_,v,g,u.trans t⟩

theorem TallAt.direct (h : TallAt A a K r j) (o : Ordered A) :
    ∃ b k q, Child A a b ∧ Contains A b j ∧ A k q a b ∧ (K < k ∨ K = k ∧ r < q) := by
  obtain ⟨i,k,q,u,s,z⟩ := h
  obtain ⟨b,g,w⟩ := (touch u).child
  exact ⟨b,k,q,g,w.trans z,g.height o w.le u,s⟩

theorem TallAt.earlier (h : TallAt A a K r j) (o : Ordered A) (l : a < i) (w : i ≤ j) :
    TallAt A a K r i := by
  obtain ⟨b,k,q,v,u,z,s⟩ := h.direct o
  rcases Nat.lt_or_ge i b with e|e
  · obtain ⟨c,g,r⟩ := (o.interval h.path l w).child
    exact ⟨c,k,q,g.height o (Nat.le_trans r.le (Nat.le_of_lt e)) z,s,r⟩
  exact ⟨b,k,q,z,s,o.between u e w⟩

theorem high_iff_tall : HighAt A a K j ↔ TallAt A a K a j := by
  constructor
  · rintro ⟨b,q,h,s⟩
    exact ⟨b,K+1,q,h,.inl (Nat.lt_succ_self _),s⟩
  rintro ⟨b,k,q,h,g,s⟩
  have := le h
  rcases Nat.eq_or_lt_of_le (by omega : K+1 ≤ k) with t|t
  · subst k;exact ⟨b,q,h,s⟩
  exact ⟨b,a,layer h t,s⟩

theorem risk_tall : Risk A t a K ↔ Tall A t a K a := by
  unfold Risk Tall
  simp only [high_iff_tall]

theorem Tall.earlier (h : Tall A t a K r) (l : u ≤ t) : Tall A u a K r := by
  obtain ⟨j,v,g⟩ := h
  exact ⟨j,Nat.le_trans l v,g⟩

theorem Tall.at_start (h : Tall A t a K r) (o : Ordered A) (l : a < t) :
    TallAt A a K r t := by
  obtain ⟨j,v,g⟩ := h
  exact g.earlier o l v

theorem Tall.last (h : Tall A t a K r) : ∃ j, t ≤ j ∧ EndAt A a K r j := by
  obtain ⟨j,v,g⟩ := h
  suffices ∀ b, ∀ i, A.n-i = b → TallAt A a K r i →
      ∃ j, i ≤ j ∧ EndAt A a K r j by
    obtain ⟨_,r',u⟩ := this _ j rfl g
    exact ⟨_,Nat.le_trans v r',u⟩
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro i e z
    by_cases u : Tall A (i+1) a K r
    · obtain ⟨j',v',z'⟩ := u
      have n := z'.path.bound
      obtain ⟨j'',v'',w⟩ := ih (A.n-j') (by omega) j' rfl z'
      exact ⟨j'',by omega,w⟩
    · exact ⟨i,Nat.le_refl _,z,u⟩

theorem EndAt.no_later (h : EndAt A a K r j) (o : Ordered A) :
    Free A (a+1) (j-a) := by
  intro k q i t l u w b
  have g := h.1.path.lt
  exact h.2 ⟨_,by omega,(h.1.earlier o l (by omega)).trans (.inr (touch b))⟩

theorem not_tall (z : ¬Tall A t a K r) (v : Uses A t a k q) :
    k < K ∨ k = K ∧ q ≤ r := by
  obtain ⟨j,l,b⟩ := v
  apply Classical.byContradiction
  intro h
  exact z ⟨j,l,j,k,q,b,by omega,.inl rfl⟩

theorem EndAt.unique (h : EndAt A a K r j) (g : EndAt A a K r i) : j = i := by
  rcases Nat.lt_trichotomy j i with l|l|l
  · exact False.elim (h.2 ⟨_,l,g.1⟩)
  · exact l
  · exact False.elim (g.2 ⟨_,l,h.1⟩)

theorem EndAt.gap (h : EndAt A a K r j) (o : Ordered A)
    (l : a < i) (v : i ≤ j) :
    (∃ q k, A k q a i ∧ (K < k ∨ K = k ∧ r < q)) ∨ ∃ b, a < b ∧ Touch A b i := by
  obtain ⟨b,k,q,g,w,p,s⟩ := (h.1.earlier o l v).direct o
  rcases w with t|t
  · subst b; exact .inl ⟨q,k,p,s⟩
  exact .inr ⟨b,g.path.lt,t⟩

end OneY.Normalization.Table
