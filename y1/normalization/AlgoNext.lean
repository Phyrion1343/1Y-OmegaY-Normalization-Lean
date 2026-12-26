import AlgoBelow

/-! # Successor labels with inherited row restrictions -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

def nextKey (M : Mat) (i : Nat) (h : Label) : Label :=
  let k := tier h
  let j := first (i+1) (fun r => h < key k r ∧ hasRow M i k r)
  if j < i+1 then key k j
  else key (k+1) (first (i+1) (fun r => hasRow M i (k+1) r))

theorem Before.gap (p : Before A i k q h) : k = tier h ∨ k = tier h + 1 := by
  have t : k ≤ tier h + 1 := by
    by_contra! a
    have b := p.greatest (J:=tier h + 1) (r:=i) (.inl rfl) (key_lt.mpr (.inl a))
    rcases label_cases h with rfl|⟨b',r,rfl⟩
    · exact key_not_le b
    rw [tier_key,key_le] at b
    omega
  have b := p.lt
  rcases label_cases h with rfl|⟨J,r,rfl⟩
  · have : tier ⊥ = 0 := rfl
    omega
  rw [key_lt] at b
  rw [tier_key] at t ⊢
  omega

theorem Shows.next_eq (u : Shows A M n) (l : i < n) (b : RowAt A i k q)
    (p : Before A i k q h) : nextKey M i h = key k q := by
  have q' := Nat.lt_succ_of_le b.le
  unfold nextKey
  dsimp only
  rcases p.gap with e|e
  · rw [←e]
    have a := first_eq (P:=fun r => h < key k r ∧ hasRow M i k r) q'
      ⟨p.lt,(u.row l).mp b⟩ (fun _ t z =>
        not_lt_of_ge (p.greatest ((u.row l).mpr z.2) (key_lt.mpr (.inr ⟨rfl,t⟩))) z.1)
    rw [a,if_pos q']
  have a := first_miss (n:=i+1) (P:=fun r => h < key (tier h) r ∧ hasRow M i (tier h) r)
    fun _ _ z => not_lt_of_ge (p.greatest ((u.row l).mpr z.2)
      (key_lt.mpr (.inl (by omega)))) z.1
  rw [a,if_neg (Nat.lt_irrefl _),←e]
  congr 1
  apply first_eq q' ((u.row l).mp b)
  intro j w g
  have v := p.greatest ((u.row l).mpr g) (key_lt.mpr (.inr ⟨rfl,w⟩))
  rcases label_cases h with rfl|⟨J,r,rfl⟩
  · exact key_not_le v
  rw [key_le] at v
  rw [tier_key] at e
  omega

theorem Shows.next_prev (u : Shows A M n) (l : i < n) (b : RowAt A i k q) :
    nextKey M i (Machine.prev M i (key k q)) = key k q := u.next_eq l b (u.prev l _ _)

theorem Shows.first_row (u : Shows A M n) (l : i < n) (b : RowAt A i k q) :
    nextKey M i ⊥ = key k q ↔ Machine.prev M i (key k q) = ⊥ := by
  have p := u.prev l k q
  constructor
  · intro e
    have z : ∀ t, t < i+1 → hasRow M i 0 t → q ≤ t := by
      intro t w g
      let P := fun j => (⊥ : Label) < key 0 j ∧ hasRow M i 0 j
      have d := first_le (P:=P) w ⟨bot_key,g⟩
      have y : first (i+1) P < i+1 := Nat.lt_of_le_of_lt d w
      change (if first (i+1) P < i+1 then key 0 (first (i+1) P)
        else _) = _ at e
      rw [if_pos y,key_eq] at e
      exact e.2 ▸ d
    have k0 : k = 0 := by
      let P := fun j => (⊥ : Label) < key 0 j ∧ hasRow M i 0 j
      have d := first_le (P:=P) (Nat.lt_succ_self i)
        ⟨bot_key,(u.row l).mp (.inl rfl)⟩
      have y : first (i+1) P < i+1 := Nat.lt_succ_of_le d
      change (if first (i+1) P < i+1 then key 0 (first (i+1) P)
        else _) = _ at e
      rw [if_pos y,key_eq] at e
      exact e.1.symm
    rcases label_cases (Machine.prev M i (key k q)) with t|⟨J,r,t⟩
    · exact t
    have g := p.lt
    rw [t,key_lt] at g
    have f := p.valid t
    have d : J = 0 := by omega
    subst J
    have := z r (Nat.lt_succ_of_le f.le) ((u.row l).mp f)
    omega
  intro e
  rw [←e,u.next_prev l b]

end OneY.Normalization.Machine
