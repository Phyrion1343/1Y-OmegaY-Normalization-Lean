import ShiftPair

/-! # Edge labels and bottom subtrees -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

def Live (A : Table) (i : Nat) := Touch A i (i+1)
def LastIn (A : Table) (i t : Nat) := ¬ Touch A i (t+1)
def Static (A : Table) (i K r : Nat) := ¬HighAt A r K i
def RowAt (A : Table) (i K r : Nat) := r = i ∨ A K r r i

structure Edge (A : Table) (i j K r : Nat) : Prop where
  bit : A K r i j
  high : ∀ ⦃k q⦄, A k q i j → k < K ∨ k = K ∧ q ≤ r

theorem Peak.edge (h : Peak A t K r i) : Edge A i t K r :=
  ⟨h.bit,fun ⦃_ _⦄ b => by have := h.high b;omega⟩

theorem Peak.change (h : Peak A t K r i) (s : Same B A n) (l : t < n) :
    Peak B t K r i := h.transport (s l).symm

theorem Edge.change (h : Edge A i t K r) (s : Same B A n) (l : t < n) :
    Edge B i t K r := ⟨(s l).mpr h.bit,fun ⦃_ _⦄ b => h.high ((s l).mp b)⟩

theorem Edge.unique (h : Edge A i j K r) (v : Edge A i j J s) : K = J ∧ r = s := by
  have := h.high v.bit;have := v.high h.bit;omega

theorem at_row (b : A k q i j) : RowAt A i k q :=
  (Nat.eq_or_lt_of_le (Table.le b)).imp_right (source b)

theorem RowAt.le (h : RowAt A i k q) : q ≤ i :=
  h.elim Nat.le_of_eq fun g => Nat.le_of_lt (lt g)

theorem RowAt.change (h : RowAt A i k q) (s : Same B A n) (l : i < n) :
    RowAt B i k q := h.imp_right (s l).mpr

theorem RowAt.down (h : RowAt A i k q) (b : A K r i j)
    (e : k < K ∨ k = K ∧ q ≤ r) : A k q i j := by
  rcases e with t|⟨rfl,t⟩
  · have w := layer b t
    rcases h with rfl|h
    · exact w
    exact refine w h
  rcases Nat.eq_or_lt_of_le t with t|t
  · rwa [t]
  apply refine b
  rcases Nat.eq_or_lt_of_le (Table.le b) with u|u
  · subst r;exact h.resolve_left (Nat.ne_of_lt t)
  exact prior (h.resolve_left (by omega)) (source b u) t

theorem RowAt.path (h : RowAt A i k q) : Contains A q i := h.imp_right touch

theorem Touch.live (h : Touch A i j) (o : Ordered A) : Live A i :=
  o.interval h (Nat.lt_succ_self _) h.lt

theorem Contains.earlier (h : Contains A i t) (g : Contains A j t) (l : i ≤ j) :
    Contains A i j := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · exact .inl e
  rcases g with rfl|g
  · exact h
  exact .inr ((h.to_touch (Nat.lt_trans e g.lt)).earlier g e)

theorem LastIn.leaf (h : LastIn A i t) (l : Contains A i t) : ¬Live A t :=
  fun v => h ((l.trans (.inr v)).to_touch (Nat.lt_succ_of_le l.le))

theorem LastIn.ends (h : LastIn A i t) (l : i ≤ t) (o : Ordered A)
    (v : Contains A i j) : j ≤ t :=
  Nat.le_of_not_lt fun b => h ((o.between v (by omega) b).to_touch (by omega))

theorem Static.self (A : Table) (i K : Nat) : Static A i K i := by
  rintro ⟨_,_,b,w⟩
  have l := lt b;have := Contains.le w;omega

theorem Touch.peak (h : Touch A i t) : ∃ K r y, Peak A t K r y := by
  obtain ⟨_,_,b⟩ := h
  exact (split_last A t).resolve_left (fun v => v b)

theorem finite_pick (P : Nat → Prop) (n : Nat) (a : ∃ i, i < n ∧ P i) :
    ∃ i, i < n ∧ P i ∧ ∀ j, j < n → P j → j ≤ i := by
  induction n with
  | zero => obtain ⟨_,e,_⟩ := a; omega
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n,Nat.lt_succ_self _,h,fun _ l _ => Nat.le_of_lt_succ l⟩
    obtain ⟨t,l,g⟩ := a
    have ts : t < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l) (by rintro rfl; contradiction)
    obtain ⟨i,il,hp,b⟩ := ih ⟨t,ts,g⟩
    refine ⟨i,by omega,hp,?_⟩
    intro j e p
    exact b j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ e) (by rintro rfl; contradiction)) p

theorem Touch.edge (h : Touch A i t) : ∃ K r, Edge A i t K r := by
  obtain ⟨k,q,b⟩ := h
  obtain ⟨m,w⟩ := A.finite
  obtain ⟨K,_,⟨r,v⟩,u⟩ := finite_pick (fun l => ∃ q, A l q i t) m ⟨k,w b,q,b⟩
  obtain ⟨g,_,a,z⟩ := finite_pick (fun l => A K l i t) t
    ⟨r,Nat.lt_of_le_of_lt (Table.le v) (Table.lt v),v⟩
  refine ⟨K,g,a,?_⟩
  intro k' q' v'
  rcases Nat.eq_or_lt_of_le (u k' (w v') ⟨q',v'⟩) with g'|g'
  · subst k'
    exact .inr ⟨rfl,z q' (Nat.lt_of_le_of_lt (Table.le v') (Table.lt v')) v'⟩
  exact .inl g'

theorem TallAt.change_prefix (h : TallAt A a K r j) (s : Same B A n) (l : j < n) :
    TallAt B a K r j := by
  obtain ⟨i,k,q,b,v,c⟩ := h
  exact ⟨i,k,q,(s (Nat.lt_of_le_of_lt c.le l)).mpr b,v,c.change s l⟩

theorem TallAt.of_child (h : TallAt A a K r j) (o : Ordered A)
    (c : Child A a i) (v : Contains A i j) :
    ∃ k q, A k q a i ∧ (K < k ∨ K = k ∧ r < q) := by
  obtain ⟨b,k,q,f,w,t⟩ := h.direct o
  rw [c.unique f v w]; exact ⟨k,q,t⟩

theorem Static.change (h : Static A i K q) (s : Same B A n) (l : i < n) :
    Static B i K q := fun z => h (high_iff_tall.mpr
      ((high_iff_tall.mp z).change_prefix s.symm l))

/-- All comparisons starting strictly inside the interval, and those
starting at its left end which have reached the required row. -/
def Passed (A : Table) (i K q t : Nat) :=
  ∀ ⦃r d j⦄, i ≤ r → j+d ≤ t → (r = i → A K q i (r+d)) → ¬Over A r d j

def Top (A : Table) (t K q : Nat) := ∃ y, Peak A t K q y

def renew (d i r : Nat) := if r = d then i else r

def Starts (A : Table) (d i J r : Nat) :=
  ∀ ⦃b⦄, Child A i b → Live A b → TallAt A i J (renew d i r) b

def Faces (A : Table) (d i : Nat) :=
  ∀ ⦃t k q⦄, Touch A i t → A k q d t → ¬ A k q i t →
    LastIn A i t ∧ ∀ ⦃K r y⦄, Peak A t K r y → y ≤ d

def OldRows (A : Table) (d i : Nat) :=
  ∀ ⦃k j t⦄, A k d d i → i ≤ j → Touch A i t → Edge A j t k d →
    (¬Edge A d i k d → LastIn A i t ∧ Top A t k d) ∧
    (TallAt A j k d t → ¬Live A t ∧ Top A t k d)

def Shields (A : Table) (d i : Nat) :=
  ∀ ⦃k t⦄, A k d d i → EndAt A i k i t → Top A t k i → Passed A i k i t

structure Mark (A : Table) (d i J r : Nat) : Prop where
  parent : Child A d i
  label : Edge A d i J r
  quiet : Static A d J r
  grows : Starts A d i J r
  face : Faces A d i
  old : OldRows A d i
  shield : Shields A d i

end OneY.Normalization.Table
