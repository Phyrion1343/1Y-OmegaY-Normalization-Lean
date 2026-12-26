import Funds

/-! # The number of bottom trees never increases -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

noncomputable section
open Finset
open scoped Classical

def forest (A : Table) := (range A.n).filter A.Blank

theorem mem_forest : i ∈ forest A ↔ i < A.n ∧ Blank A i := by
  simp only [forest,mem_filter,mem_range]

theorem Blank.miss (v : Blank A i) (h : Touch A j i) : False := by
  obtain ⟨_,_,b⟩ := h
  exact v b

theorem has_tree (A : Table) (v : j < A.n) :
    ∃ i ∈ A.forest, Contains A i j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases split_last A j with h|⟨_,_,_,p⟩
    · exact ⟨j,mem_forest.mpr ⟨v,h⟩,.inl rfl⟩
    obtain ⟨i,e,g⟩ := ih _ p.left (Nat.lt_trans p.left v)
    exact ⟨i,e,g.trans (.inr (touch p.bit))⟩

theorem trees_width (A : Table) (p : 0 < L)
    (z : ∀ ⦃i t⦄, Touch A i t → t+1 ≤ i+L) : A.n ≤ A.forest.card * L := by
  have h : range A.n ⊆ A.forest.biUnion (fun i => Ico i (i+L)) := by
    intro j l
    obtain ⟨i,v,m⟩ := has_tree A (mem_range.mp l)
    refine mem_biUnion.mpr ⟨i,v,mem_Ico.mpr ⟨m.le,?_⟩⟩
    rcases m with rfl|m
    · omega
    exact z m
  have b := Nat.le_trans (card_le_card h) (card_biUnion_le)
  simpa using b

theorem Ins.fewer_roots (z : Ins A B a L) : A.forest.card ≤ B.forest.card := by
  apply card_le_card_of_injOn (push a L)
  · intro i h
    obtain ⟨l,b⟩ := mem_forest.mp h
    exact mem_forest.mpr ⟨by rw [z.width];unfold push;split <;>omega,
      fun ⦃_ _ _⦄ e => b (z.project_bit e)⟩
  exact fun _ _ _ _ e => (push_inj _ _).mp e

theorem Ins.only_descendants (z : Ins A B a L)
    (g : ∀ ⦃j⦄, a ≤ j → j < a+L → ¬Blank B j) :
    B.forest.card ≤ A.forest.card := by
  have e : ∀ ⦃j⦄, j ∈ B.forest → push a L (pull a L j) = j := by
    intro j l
    obtain ⟨v,h⟩ := mem_forest.mp l
    rcases Nat.lt_or_ge j a with k|k
    · rw [pull_left _ (Nat.le_of_lt k),push_left _ k]
    have u := Nat.le_of_not_lt (fun y => g k y h)
    obtain ⟨b,rfl⟩ := push_onto (j:=j) L (Nat.le_refl a) (by rw [push_base];exact u)
    rw [pull_push]
  apply card_le_card_of_injOn (pull a L)
  · intro j b
    obtain ⟨v,h⟩ := mem_forest.mp b
    rw [z.width] at v
    have y := e b
    refine mem_forest.mpr ⟨?_,fun ⦃_ _ _⦄ t => h (by rw [← y];exact z.rel.mpr t)⟩
    have := z.size;unfold push at y;split at y <;> omega
  intro i b j c f
  rw [← e b,← e c,f]
end


theorem Division.fewer_roots (v' : Division A B a H g x) :
    B.forest.card ≤ A.forest.card := by
  obtain ⟨S,y,t'⟩ := v'.skipped
  apply Nat.le_trans _ y.fewer_roots
  apply t'.only_descendants
  intro j l u e
  have z := v'.left
  rcases Nat.eq_or_lt_of_le l with h|h
  · subst j;exact e v'.link
  exact e.miss (v'.valid.interval v'.end_path h (by omega))

variable {w : Gate A} {plan : Plan w}

theorem Assembly.fewer_roots (v' : Assembly plan S F B c)
    (l : Touch A c w.a ∨ c = w.a) : B.forest.card ≤ S.forest.card := by
  have r := plan.proj_root.change v'.block (Nat.lt_succ_self _)
  apply v'.paste.ins.only_descendants
  intro j f e z
  rw [v'.paste.len] at e
  rcases Nat.lt_or_ge w.a j with q|q
  · rcases Nat.lt_or_ge w.x j with y|y
    · have := v'.width
      have g : j = w.x+1 := by omega
      subst j;exact z.miss (v'.spacer_child e).path
    exact z.miss (v'.valid.interval r q y)
  have p := l.resolve_right (by omega)
  exact z.miss (v'.valid.interval (p.change v'.pre w.cut) f q)

theorem CoreStep.roots (z : CoreStep A B) : B.forest.card ≤ A.forest.card := by
  obtain ⟨w,_,e⟩ := z
  obtain ⟨_,r⟩ := e.provenance
  cases r with
  | independent _ v => exact v.fewer_roots
  | plain p q i u =>
    have t : Assembly p _ _ B w.a := ⟨.inl ⟨rfl,rfl,q,i⟩,u⟩
    exact (t.fewer_roots (.inr rfl)).trans i.fewer_roots
  | @split S F c L s j p h l e a u =>
    have t : Assembly p S F B c := ⟨.inr ⟨_,_,_,h,l,e,a⟩,u⟩
    apply Nat.le_trans _ e.fewer_roots
    apply t.fewer_roots
    rcases Nat.eq_or_lt_of_le h.left with b|b
    · exact .inr b
    exact .inl (w.valid.interval e.high.1.path b (by have := p.first;omega))

end OneY.Normalization.Table
