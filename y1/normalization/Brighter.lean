import Addresses

/-! # A first difference in relative coordinates -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

/-- For a first difference at column t, even the addresses used in
different diagrams are ordered on the same external path. -/
theorem Same.order_addr (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (g : Touch A j t) (e : Touch B b t) (l : j < b) :
    A.addr i j < B.addr i b := by
  have h : Touch B j t ∨ i ≤ j := by
    rcases Nat.lt_or_ge j i with u|u
    · exact .inl (((g.earlier v u).change s v.lt).trans v')
    exact .inr u
  rw [← s.addr v.lt g.lt]
  rcases h with h|h
  · exact addr.lt v' h e l
  unfold Table.addr;split <;> split <;> omega

theorem Same.eq_addr (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (g : Touch A j t) (e : Touch B b t) (l : A.addr i j = B.addr i b) : j = b := by
  rcases Nat.lt_trichotomy j b with u|u|u
  · exact False.elim (Nat.ne_of_lt (s.order_addr v v' g e u) l)
  · exact u
  exact False.elim (Nat.ne_of_lt (s.symm.order_addr v' v e g u) l.symm)

theorem eq_depth_at (g : A k q b t) (f : A k r b t) (w : A.depth q = A.depth r) :
    q = r := by
  have h := touch (root g)
  have v := touch (root f)
  rcases Nat.lt_trichotomy q r with l|l|l
  · exact False.elim (Nat.ne_of_lt ((ancestors_lt h v).mpr l) w)
  · exact l
  exact False.elim (Nat.ne_of_lt ((ancestors_lt v h).mpr l) w.symm)

theorem price.depth_eq (z : A.depth q ≤ D) (y : A.depth r ≤ D)
    (e : price A.depth (D+1) k q = price A.depth (D+1) K r) :
    k = K ∧ A.depth q = A.depth r := by
  rcases Nat.lt_trichotomy k K with l|l|l
  · exact False.elim (Nat.ne_of_lt (price.up (Nat.lt_succ_of_le z) l) e)
  · subst K;unfold price at e;omega
  exact False.elim (Nat.ne_of_lt (price.up (Nat.lt_succ_of_le y) l) e.symm)

theorem Same.above (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (w : Touch B b t)
    (h : ∀ ⦃k q j⦄, b < j → j < t → (A k q j t ↔ B k q j t))
    (l : B.addr i b < u) : A.piece D i t u r ↔ B.piece D i t u r := by
  constructor
  · rintro ⟨j,k,q,g,e,y⟩
    have z := Table.lt g
    have a : b < j := by
      rcases Nat.lt_trichotomy b j with m|m|m
      · exact m
      · subst j;rw [s.addr v.lt w.lt] at l;omega
      have := s.order_addr v v' (touch g) w m;omega
    exact ⟨_,_,_,(h a z).mp g,by rw [s.addr v.lt z];exact e,
      by unfold price;rw [s.depth (Nat.lt_of_le_of_lt (Table.le g) z)];exact y⟩
  rintro ⟨j,k,q,g,e,y⟩
  have z := Table.lt g
  have a : b < j := by
    rcases Nat.lt_trichotomy b j with m|m|m
    · exact m
    · subst j;omega
    have := addr.lt v' (touch g) w m;omega
  rw [s.addr v.lt z] at e
  unfold price at y;rw [s.depth (Nat.lt_of_le_of_lt (Table.le g) z)] at y
  exact ⟨_,_,_,(h a z).mpr g,e,y⟩


theorem Same.brighter (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (g : B k q b t) (m : ¬A k q b t)
    (z : ∀ j, B.depth j ≤ D) (y : k < M) :
    A.density D M i t (B.addr i b) < B.density D M i t (B.addr i b) := by
  have h : ∀ {r}, A.piece D i t (B.addr i b) r →
      ∃ K a, B K a b t ∧ price B.depth (D+1) K a = r := by
    rintro r ⟨j,K,a,f,e,h⟩
    have j' := Table.lt f
    have u := s.eq_addr v v' (touch f) (touch g) e
    subst j
    refine ⟨_,_,nested_bits s (Table.lt g) g f m,?_⟩
    unfold price; rw [s.depth (Nat.lt_of_le_of_lt (Table.le f) j')];exact h
  apply Finset.card_lt_card
  constructor
  · intro r b'
    obtain ⟨u,e⟩ := mem_units.mp b'
    obtain ⟨K,a,f,g'⟩ := h e
    exact mem_units.mpr ⟨u,_,_,_,f,rfl,g'⟩
  intro a'
  have p := a' (mem_units.mpr ⟨price.bound (Nat.lt_succ_of_le (z q)) y,
    _,_,_,g,rfl,rfl⟩)
  have p' := (mem_units.mp p).2
  obtain ⟨j,K,a,f,e,w⟩ := p'
  have b' := s.eq_addr v v' (touch f) (touch g) e
  subst j
  have l := Nat.lt_of_le_of_lt (Table.le f) (Table.lt f)
  unfold price at w;rw [← s.depth l] at w
  obtain ⟨rfl,e'⟩ := price.depth_eq (z a) (z q) w
  have eq := eq_depth_at (nested_bits s (Table.lt g) g f m) g e'
  subst a;exact m f

end OneY.Normalization.Table
