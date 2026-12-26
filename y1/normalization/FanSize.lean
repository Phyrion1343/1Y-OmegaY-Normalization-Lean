import Score

/-! # Measuring a part of a subtree by its direct children -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

noncomputable section
open Finset
open scoped Classical

def children (A : Table) (i t : Nat) :=
  (range (t+1)).filter (fun j => Child A i j)

def degree (A : Table) (i t : Nat) := (A.children i t).card

theorem mem_children : j ∈ children A i t ↔ j ≤ t ∧ Child A i j := by
  simp only [children,mem_filter,mem_range,Nat.lt_succ_iff]

theorem degree.le (A : Table) (i t : Nat) : degree A i t ≤ t-i := by
  have e : A.children i t ⊆ Ioc i t := by
    intro j l
    obtain ⟨u,h⟩ := mem_children.mp l
    exact mem_Ioc.mpr ⟨h.path.lt,u⟩
  simpa only [degree,Nat.card_Ioc] using card_le_card e

theorem degree.mono (A : Table) (i : Nat) (h : u ≤ t) : degree A i u ≤ degree A i t := by
  apply card_le_card
  intro j l
  exact mem_children.mpr ((mem_children.mp l).imp_left (fun g => Nat.le_trans g h))

theorem degree.more (z : Child A i t) (v : u < t) : degree A i u < degree A i t := by
  apply card_lt_card
  refine ⟨?_,fun e => Nat.not_le_of_lt v (mem_children.mp (e (mem_children.mpr ⟨Nat.le_refl _,z⟩))).1⟩
  intro j l
  exact mem_children.mpr ((mem_children.mp l).imp_left (fun g => Nat.le_trans g (Nat.le_of_lt v)))

theorem degree.cover (A : Table) (i u t : Nat) :
    degree A i t ≤ degree A i u + (t-u) := by
  have e : A.children i t ⊆ A.children i u ∪ Ioc u t := by
    intro j l
    obtain ⟨v,g⟩ := mem_children.mp l
    rcases Nat.lt_or_ge u j with z|z
    · exact mem_union.mpr (.inr (mem_Ioc.mpr ⟨z,v⟩))
    exact mem_union.mpr (.inl (mem_children.mpr ⟨z,g⟩))
  simpa only [degree,Nat.card_Ioc] using Nat.le_trans (card_le_card e) (card_union_le _ _)


theorem degree.map (f : Nat → Nat)
    (e : ∀ ⦃c⦄, c ≤ u → Child B a c → f c ≤ t ∧ Child A i (f c))
    (h : ∀ ⦃b c⦄, b ≤ u → Child B a b → c ≤ u → Child B a c → f b = f c → b = c) :
    degree B a u ≤ degree A i t := by
  apply card_le_card_of_injOn f
  · intro c l
    obtain ⟨v,g⟩ := mem_children.mp l
    exact mem_children.mpr (e v g)
  intro b l c m
  obtain ⟨v,g⟩ := mem_children.mp l
  obtain ⟨w,z⟩ := mem_children.mp m
  exact h v g w z

theorem degree.extra (E : Finset Nat) (f : Nat → Nat)
    (e : ∀ ⦃c⦄, c ≤ u → Child B a c → c ∉ E → f c ≤ t ∧ Child A i (f c))
    (h : ∀ ⦃b c⦄, b ≤ u → Child B a b → b ∉ E →
      c ≤ u → Child B a c → c ∉ E → f b = f c → b = c) :
    degree B a u ≤ degree A i t + E.card := by
  have k : (B.children a u \ E).card ≤ degree A i t := by
    apply card_le_card_of_injOn f
    · intro c l
      obtain ⟨z,b⟩ := mem_sdiff.mp l
      obtain ⟨v,g⟩ := mem_children.mp z
      exact mem_children.mpr (e v g b)
    intro b l c m
    obtain ⟨z,y⟩ := mem_sdiff.mp l
    obtain ⟨v,g⟩ := mem_children.mp z
    obtain ⟨z,t'⟩ := mem_sdiff.mp m
    obtain ⟨w,q⟩ := mem_children.mp z
    exact h v g y w q t'
  have y : B.children a u ⊆ (B.children a u \ E) ∪ E := by
    intro j l
    by_cases w : j ∈ E
    · exact mem_union.mpr (.inr w)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨l,w⟩))
  exact Nat.le_trans (Nat.le_trans (card_le_card y) (card_union_le _ _)) (Nat.add_le_add_right k _)

theorem degree.change (s : Same B A x) (l : t < x) : degree A i t = degree B i t := by
  suffices children A i t = children B i t by unfold degree;rw [this]
  ext j;rw [mem_children,mem_children]
  exact ⟨fun ⟨u,f⟩ => ⟨u,f.change s (Nat.lt_of_le_of_lt u l)⟩,
    fun ⟨u,f⟩ => ⟨u,f.change s.symm (Nat.lt_of_le_of_lt u l)⟩⟩

def Small (A : Table) (i t k : Nat) :=
  ∀ ⦃b x⦄, Child A i b → b ≤ t → Contains A b x → x+1 ≤ b+k

/-- Width from branch lengths and number of children. -/
theorem Small.width (v : Small A i t k) (w : Ordered A) (z : Touch A i t) :
    t ≤ i + degree A i t * k := by
  suffices ∀ j, i ≤ j → j ≤ t → j ≤ i + degree A i j * k from
    this t (Nat.le_of_lt z.lt) (Nat.le_refl _)
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro a b
    rcases Nat.eq_or_lt_of_le a with e|e
    · omega
    obtain ⟨c,f,g⟩ := (w.interval z e b).child
    have c' := f.path.lt
    have m := g.le
    have e' := v f (Nat.le_trans m b) g
    have y := ih (c-1) (by omega) (by omega) (by omega)
    have p := degree.more f (show c-1 < c by omega)
    have q := degree.mono A i m
    have r := Nat.mul_le_mul_right k (Nat.lt_of_lt_of_le p q)
    rw [Nat.succ_mul] at r
    omega

end

end OneY.Normalization.Table
