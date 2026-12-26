import AlgoGate

/-! # The end of a high branch is exactly the last affected column -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def linked (M : Mat) (i j : Nat) := i < j ∧ M j i ≠ ⊥
def within (M : Mat) (i j : Nat) := i = j ∨ linked M i j
def above (M : Mat) (a : Nat) (h : Label) (i : Nat) := a < i ∧ h < M i a

instance (M : Mat) (i j : Nat) : Decidable (linked M i j) := by
  unfold linked;infer_instance
instance (M : Mat) (i j : Nat) : Decidable (within M i j) := by
  unfold within;infer_instance
instance (M : Mat) (a : Nat) (h : Label) (i : Nat) : Decidable (above M a h i) := by
  unfold above;infer_instance

/-- Last direct entry higher than the threshold, extended through
the rest of its bottom branch. Failure is represented by n. -/
def endpoint (M : Mat) (n a : Nat) (h : Label) :=
  let i := last n (above M a h)
  if i < n then last n (within M (child M i a)) else n

def reaches (M : Mat) (n t a : Nat) (h : Label) :=
  let e := endpoint M n a h
  t ≤ e ∧ e < n

instance (M : Mat) (n t a : Nat) (h : Label) : Decidable (reaches M n t a h) := by
  unfold reaches;dsimp only;infer_instance

theorem linked_iff (u : Shows A M n) (l : j < n) :
    linked M i j ↔ Touch A i j := by
  exact ⟨fun e => (u l e.1).yes.mp e.2,fun e => ⟨e.lt,(u l e.lt).yes.mpr e⟩⟩

theorem within_iff (u : Shows A M n) (l : j < n) :
    within M i j ↔ Contains A i j := or_congr Iff.rfl (linked_iff u l)

theorem above_iff (u : Shows A M n) (l : i < n) :
    above M a (key K r) i ↔ ∃ k q, A k q a i ∧ (K < k ∨ K = k ∧ r < q) := by
  constructor
  · rintro ⟨b,e⟩
    rcases label_cases (M i a) with g|⟨k,q,g⟩
    · exact False.elim (not_lt_of_ge (g.trans_le bot_le) e)
    exact ⟨k,q,(u l b).get g,key_lt.mp (e.trans_eq g)⟩
  rintro ⟨k,q,b,e⟩
  exact ⟨Table.lt b,lt_of_lt_of_le (key_lt.mpr e) ((u l (Table.lt b)).high b)⟩

theorem top_reaches (u : Shows A M n) (l : i < n)
    (p : above M a (key K r) i) (o : Ordered A) :
    ∀ ⦃j⦄, Contains A (child M i a) j → TallAt A a K r j := by
  obtain ⟨k,q,b,e⟩ := (above_iff u l).mp p
  obtain ⟨c,z,y⟩ := (touch b).child
  rw [u.child_eq l z y]
  exact fun ⦃_⦄ v => ⟨c,k,q,z.height o y.le b,e,v⟩

theorem endpoint_eq (u : Shows A M A.n) (o : Ordered A)
    (h : EndAt A a K r t) : endpoint M A.n a (key K r) = t := by
  obtain ⟨b,k,q,g,s,v,f⟩ := h.1.direct o
  let i := last A.n (above M a (key K r))
  obtain ⟨e,l⟩ := last_found (P:=above M a (key K r)) (Table.bound v)
    ((above_iff u (Table.bound v)).mpr ⟨k,q,v,f⟩)
  change i < A.n at e
  change b ≤ i at l
  have y : above M a (key K r) i := last_ok e
  have z : i ≤ t := by
    obtain ⟨k,q,j,m⟩ := (above_iff u e).mp y
    exact Nat.le_of_not_lt fun w => h.2 ⟨i,w,i,k,q,j,m,.inl rfl⟩
  have c : Contains A b i := by
    rcases Nat.eq_or_lt_of_le l with a|a
    · exact .inl a
    exact .inr (o.interval (s.resolve_left (by omega)) a z)
  have bnd := h.1.path.bound
  change (if i < A.n then last A.n (within M (child M i a)) else A.n) = t
  rw [if_pos e,u.child_eq e g c]
  apply last_eq bnd ((within_iff u bnd).mpr s)
  intro j w f' p'
  exact h.2 ⟨j,w,b,k,q,v,f,(within_iff u f').mp p'⟩

theorem reaches_iff (u : Shows A M A.n) (o : Ordered A) :
    reaches M A.n t a (key K r) ↔ Tall A t a K r := by
  constructor
  · intro h
    let i := last A.n (above M a (key K r))
    let j := last A.n (within M (child M i a))
    have f : i < A.n := by
      by_contra z
      have e : endpoint M A.n a (key K r) = A.n := by
        change (if i < A.n then j else A.n) = A.n
        rw [if_neg z]
      exact Nat.ne_of_lt h.2 e
    have e : endpoint M A.n a (key K r) = j := by
      change (if i < A.n then j else A.n) = j
      rw [if_pos f]
    have a' : t ≤ j ∧ j < A.n := e ▸ (show t ≤ endpoint M A.n a (key K r) ∧
      endpoint M A.n a (key K r) < A.n from h)
    have g : above M a (key K r) i := last_ok f
    exact ⟨j,a'.1,top_reaches u f g o
      ((within_iff u a'.2).mp (last_ok (P:=within M (child M i a)) a'.2))⟩
  intro h
  obtain ⟨j,l,v⟩ := h.last
  change t ≤ endpoint M A.n a (key K r) ∧ endpoint M A.n a (key K r) < A.n
  rw [endpoint_eq u o v]
  exact ⟨l,v.1.path.bound⟩

end OneY.Normalization.Machine
