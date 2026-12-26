import AlgoPredict
import Returns

/-! # First failure and reachable scanned prefixes -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

variable {p : Rise A G m K r a}

theorem Periodic.start (z : Periodic p Z) : Same Z A (m+1) :=
  z.tiles.start.trans p.same

theorem Periodic.predict (z : Periodic p Z) (u : Shows A M A.n)
    (l : m < t) (w : t < A.n) (s : Same A Z t) :
    Column Z t (predict M (anchor M m) m t) := by
  rw [(controller u p.bound_col p).2]
  have b := Nat.le_mul_of_pos_right (A.n+1) (Nat.sub_pos_of_lt p.peak.left)
  exact predict_column (u.change s.symm w.le) z.tiles p.peak.left l (by unfold border;omega)

def test (M : Mat) (m t : Nat) :=
  cmp (predict M (anchor M m) m t) (M t) t

theorem Periodic.test_iff (z : Periodic p Z) (u : Shows A M A.n)
    (l : m < t) (w : t < A.n) (s : Same A Z t) :
    (test M m t = .eq ↔ Match Z t A t t) ∧
    (test M m t = .lt ↔ Short Z t A t t) ∧
    (test M m t = .gt ↔ Short A t Z t t) :=
  cmp_iff (z.predict u l w s) (u w) s.symm le_rfl le_rfl

theorem Periodic.matched (z : Periodic p Z) (u : Shows A M A.n)
    (l : m < t) (w : t ≤ A.n) :
    Same A Z t ↔ ∀ j < t, m < j → test M m j = .eq := by
  constructor
  · intro e j f g
    exact (z.test_iff u g (Nat.lt_of_lt_of_le f w) (e.restrict f.le)).1.mpr (e.symm.match_col f)
  intro h
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
    · exact z.start.symm
    have s := ih b (Nat.le_of_succ_le w) (fun j f => h j (Nat.lt_succ_of_lt f))
    have f := (z.test_iff u b w s).1.mp (h _ (Nat.lt_succ_self t) b)
    exact s.extend f.symm

theorem Periodic.prefix (z : Periodic p Z)
    (w : t ≤ A.n) (s : Same A Z t) : Comes (A.take t) G := by
  have e := desc_prefix z.desc (w.trans z.width)
  rw [s.symm.cuts (w.trans z.width) w] at e
  exact .inr e

theorem Periodic.next (z : Periodic p Z) (w : t < A.n)
    (s : Same A Z t) (h : Short A t Z t t) {R : Table}
    (b : Rise A R t J q y) : Comes R G := by
  have l := z.width
  have e := b.below (((take_same Z (t+1)).restrict (Nat.le_succ _)).trans s.symm)
    (h.change_right (take_same _ _)) (z.ord.trim _) (Nat.min_eq_left (by omega))
  exact e.trans (.inr (desc_prefix z.desc (by omega)))

/-- Scan forward. Equality continues the same stream, a smaller
input raises its current column, and a larger input ends the scan. -/
def cursor (M : Mat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel+1, i, j =>
    match test M j i with
    | .eq => cursor M fuel (i+1) j
    | .gt => cursor M fuel (i+1) i
    | .lt => some (j,i)

def From (A G : Table) : Option (Nat × Nat) → Prop
  | none => Comes A G
  | some (m,t) => (∃ a, Blocks A a m t) ∧ Comes (A.take t) G ∧
      ∃ T k q a, Rise A T m k q a ∧ Comes T G

theorem From.earlier {v : Option (Nat × Nat)} (h : From A G v) (b : Comes G F) :
    From A F v := by
  rcases v with _|⟨m,t⟩
  · exact Comes.trans h b
  obtain ⟨T,k,q,a,p',r'⟩ := h.2.2
  exact ⟨h.1,h.2.1.trans b,T,k,q,a,p',r'.trans b⟩

theorem cursor_ok (u : Shows A M A.n) (o : Ordered A) (z : Periodic p Z)
    (l : m < t) (s : Same A Z t) (e : t+n = A.n) :
    From A G (cursor M n t m) := by
  induction n generalizing m t K r a G Z with
  | zero =>
    have g := z.prefix (by omega) s
    rw [take_long (by omega)] at g
    exact g
  | succ n ih =>
    have y : t < A.n := by omega
    have h := z.test_iff u l y s
    rw [cursor]
    cases f : test M m t with
    | eq =>
      exact ih z (Nat.lt_succ_of_lt l) (s.extend (h.1.mp f).symm) (by omega)
    | lt =>
      exact ⟨⟨_,p.overshoot y l z.stride s (h.2.1.mp f)⟩,z.prefix y.le s,G,K,r,a,p,.inl rfl⟩
    | gt =>
      obtain ⟨T,J,q,b,v⟩ := o.rise (by omega : 0 < t) y
      obtain ⟨Y,d⟩ := periodic v
      exact (ih d (Nat.lt_succ_self _) d.start.symm (by omega)).earlier
        (z.next y s (h.2.2.mp f) v)

def locate (M : Mat) (n : Nat) :=
  if n ≤ 2 then none else cursor M (n-2) 2 1

theorem locate_spec (u : Shows A M A.n) (o : Ordered A) :
    match locate M A.n with
    | none => Regular A
    | some (m,t) => (∃ a, Blocks A a m t) ∧ Prior A t := by
  unfold locate
  by_cases h : A.n ≤ 2
  · rw [if_pos h];exact (Standard.short o h).regular
  rw [if_neg h]
  obtain ⟨G,K,r,a,v⟩ := o.rise (by omega : 0 < 1) (by omega)
  obtain ⟨Z,s⟩ := periodic v
  have w := cursor_ok u o s (Nat.lt_succ_self _) s.start.symm
    (by omega : 2 + (A.n-2) = A.n)
  have y := Standard.short v.ordered (Nat.le_of_eq v.width)
  cases f : cursor M (A.n-2) 2 1 with
  | none =>
    rw [f] at w
    exact (y.comes w).regular
  | some b =>
    obtain ⟨m,t⟩ := b
    rw [f] at w
    exact ⟨w.1,(y.comes w.2.1).regular⟩

end OneY.Normalization.Machine
