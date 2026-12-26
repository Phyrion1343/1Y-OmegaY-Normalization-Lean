import AlgoCursor

/-! # The executable shortest-period search finds a genuine shortest failure -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

/-- Test a proposed controller against the segment ending at t. -/
def accepts (M : Mat) (m t : Nat) :=
  0 < m ∧ m < t ∧ (∀ j < t, m < j → test M m j = .eq) ∧ test M m t = .lt

instance (M : Mat) (m t : Nat) : Decidable (accepts M m t) := by
  unfold accepts;infer_instance

theorem accepts_iff (u : Shows A M A.n) (o : Ordered A) (w : t < A.n) :
    accepts M m t ↔ Blocks A (anchor M m) m t := by
  constructor
  · rintro ⟨g,l,h,f⟩
    obtain ⟨G,K,r,a,p⟩ := o.rise g (Nat.lt_trans l w)
    obtain ⟨Z,z⟩ := periodic p
    have s := (z.matched u l w.le).mpr h
    rw [(controller u p.bound_col p).2]
    exact p.overshoot w l z.stride s ((z.test_iff u l w s).2.1.mp f)
  rintro ⟨v,G,K,r,p⟩
  obtain ⟨Z,z⟩ := periodic p
  have l := v.start
  obtain ⟨s,e⟩ := v.stream (z.stride.restrict (by omega)) z.start
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) v.left,l,
    (z.matched u l w.le).mp s.symm,(z.test_iff u l w s.symm).2.1.mpr e⟩

theorem blocks_accept (u : Shows A M A.n) (o : Ordered A) (v : Blocks A a m t) :
    accepts M m t ∧ anchor M m = a := by
  obtain ⟨G,K,r,p⟩ := v.2
  have e := (controller u p.bound_col p).2
  exact ⟨(accepts_iff u o v.1.bound_end).mpr (by rwa [e]),e⟩

theorem locate_none (u : Shows A M A.n) (o : Ordered A) :
    locate M A.n = none ↔ Regular A := by
  have e := locate_spec u o
  cases h : locate M A.n with
  | none =>
    rw [h] at e
    exact iff_of_true rfl e
  | some b =>
    obtain ⟨m,t⟩ := b
    rw [h] at e
    obtain ⟨_,a⟩ := e.1
    exact iff_of_false (by simp) (fun w => w a.1.period)

theorem locate_some (u : Shows A M A.n) (o : Ordered A)
    (h : locate M A.n = some (m,t)) :
    accepts M m t ∧ t < A.n ∧ Prior A t := by
  have e := locate_spec u o
  rw [h] at e
  obtain ⟨_,a⟩ := e.1
  exact ⟨(blocks_accept u o a).1,a.1.bound_end,e.2⟩

def period (M : Mat) (m : Nat) := m - anchor M m

/-- Start with the controller returned by the initial scan, then
try shorter periods only. Ties keep the incumbent. -/
def best (M : Mat) (t : Nat) : Nat → Nat → Nat
  | 0, j => j
  | i+1, j =>
    if period M j ≤ 1 then j else
    if period M (i+1) < period M j ∧ accepts M (i+1) t then best M t i (i+1)
    else best M t i j

theorem best_ok (u : Shows A M A.n) (o : Ordered A) (w : t < A.n)
    (n : Nat) (h : accepts M m t) :
    accepts M (best M t n m) t ∧ period M (best M t n m) ≤ period M m ∧
    ∀ j ≤ n, accepts M j t → period M (best M t n m) ≤ period M j := by
  induction n generalizing m with
  | zero =>
    rw [best]
    exact ⟨h,le_rfl,fun j e f => False.elim (Nat.not_le_of_lt f.1 e)⟩
  | succ i ih =>
    rw [best]
    split
    · rename_i z
      refine ⟨h,le_rfl,fun j _ f => z.trans ?_⟩
      exact ((accepts_iff u o w).mp f).1.period.width
    split
    · rename_i z
      obtain ⟨a,b,c⟩ := ih z.2
      refine ⟨a,b.trans z.1.le,?_⟩
      intro j t' q'
      rcases Nat.eq_or_lt_of_le t' with rfl|e
      · exact b
      exact c _ (Nat.le_of_lt_succ e) q'
    rename_i z
    obtain ⟨a,b,c⟩ := ih h
    refine ⟨a,b,?_⟩
    intro j t' q'
    rcases Nat.eq_or_lt_of_le t' with rfl|e
    · exact b.trans (Nat.le_of_not_lt (fun y => z ⟨y,q'⟩))
    exact c _ (Nat.le_of_lt_succ e) q'

def shortest (M : Mat) (m t : Nat) := best M t (t-1) m

theorem shortest_ok (u : Shows A M A.n) (o : Ordered A)
    (h : locate M A.n = some (m,t)) :
    Shortest A (anchor M (shortest M m t)) (shortest M m t) t := by
  classical
  obtain ⟨a,w,v⟩ := locate_some u o h
  obtain ⟨b,_,g⟩ := best_ok u o w (t-1) a
  have z := ((accepts_iff u o w).mp b).1
  have e : ∃ d, ∃ i j, Excess A i j t ∧ j-i = d := ⟨_,_,_,z,rfl⟩
  obtain ⟨i,j,p,r⟩ := Nat.find_spec e
  have y : Shortest A i j t :=
    ⟨p,v,fun ⦃_ _⦄ x => r.symm ▸ Nat.find_min' e ⟨_,_,x,rfl⟩⟩
  obtain ⟨s,f⟩ := blocks_accept u o (show Blocks A i j t from ⟨p,y.controller o⟩)
  have q := g j (Nat.le_sub_one_of_lt p.start) s
  unfold period at q
  rw [f] at q
  exact ⟨z,v,fun ⦃_ _⦄ x => q.trans (y.least x)⟩

#print axioms shortest_ok

end OneY.Normalization.Machine
