import ScaleAllotment

/-!
The number of bottom-level roots cannot increase. From local preservation of both child-count bounds to a uniform bound on whole runs.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat} {K J H P : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
noncomputable section
open Finset
open scoped Classical

def forest (A : Table) := (range A.n).filter A.Blank

theorem mem_forest : i ∈ forest A ↔ i < A.n ∧ Blank A i := by
  simp only [forest,mem_filter,mem_range]

theorem Blank.miss (v : Blank A i) (h : Touch A j i) : False := by
  obtain ⟨_,b⟩ := h
  exact v b

theorem has_tree (A : Table) (v : j < A.n) :
    ∃ i ∈ A.forest, Contains A i j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases split_last A j with h|⟨_,_,p⟩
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
      fun ⦃_ _⦄ e => (by obtain ⟨_,_,_,_,y⟩ := z.old e; exact b y)⟩
  exact fun _ _ _ _ e => (pushMono _ _).injective e

theorem Ins.only_descendants (z : Ins A B a L)
    (g : ∀ ⦃j⦄, a ≤ j → j < a+L → ¬Blank B j) :
    B.forest.card ≤ A.forest.card := by
  have e : ∀ ⦃j⦄, j ∈ B.forest → push a L (pull a L j) = j := by
    intro j l
    obtain ⟨v,h⟩ := mem_forest.mp l
    rcases Nat.lt_or_ge j a with k|k
    · rw [pull_left k,push_left k]
    have u := Nat.le_of_not_lt (fun y => g k y h)
    obtain ⟨b,rfl⟩ := push_onto (j:=j) L (Nat.le_refl a) (by rw [push_at];exact u)
    rw [pull_push]
  apply card_le_card_of_injOn (pull a L)
  · intro j b
    obtain ⟨v,h⟩ := mem_forest.mp b
    rw [z.width] at v
    have y := e b
    refine mem_forest.mpr ⟨?_,fun ⦃_ _⦄ t => h (by rw [← y];exact z.rel.mpr t)⟩
    have := z.size;unfold push at y;split at y <;> omega
  intro i b j c f
  rw [← e b,← e c,f]
end


theorem Division.fewer_roots (v' : Division A B a H x) :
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
  | @split S F c j L p h l e a u =>
    have t : Assembly p S F B c := ⟨.inr ⟨_,_,h,l,e,a⟩,u⟩
    apply Nat.le_trans _ e.fewer_roots
    apply t.fewer_roots
    rcases Nat.eq_or_lt_of_le h.left with b|b
    · exact .inr b
    exact .inl (w.valid.interval e.high.1.path b (by have := p.first;omega))

variable {h : Bar}

def Passes :=
  ∀ ⦃A B : Table⦄ ⦃o p : Nat → Nat⦄ ⦃n M L g⦄ ⦃w : Gate A⦄,
    Source A o n M L g → Chart B (o ∘ p) n M →
    Shortest A w.a w.m w.last → Provenance w B p → Account B (o ∘ p) n M L g

/-- Start every origin at its own index and update by the actual
choice of the controller and its suffix plan. -/
inductive Journey (X : Table) (M : Nat) : Table → (Nat → Nat) → Prop
  | start (v : Ordered X) (l : Limited X M) : Journey X M X id
  | next {A B : Table} {o p : Nat → Nat} {w : Gate A}
      (prev : Journey X M A o) (v : Shortest A w.a w.m w.last)
      (t : Provenance w B p) (e : CoreStep A B) :
      Journey X M B (o ∘ p)

theorem Journey.chart (j : Journey X M A o) : Chart A o X.n M := by
  induction j with
  | start v l => exact ⟨v,Tagged.initial _,l⟩
  | next _ v t e ih =>
    obtain ⟨_,y⟩ := e.edit.change
    exact ⟨y.valid,t.transport v ih.tags,e.limited ih.levels⟩

theorem Journey.roots (j : Journey X M A o) : A.forest.card ≤ X.forest.card := by
  induction j with
  | start => exact Nat.le_refl _
  | next _ _ _ e ih => exact e.roots.trans ih

def Sizes (X : Table) (M L g : Nat) :=
  ∀ ⦃A : Table⦄ ⦃o : Nat → Nat⦄, Journey X M A o → Smaller A o X.n M L g

theorem Journey.source (r : Passes) (j : Journey X M A o) (p : 0 < L) (l : X.n ≤ L)
    (s : Sizes X M L g) : Source A o X.n M L g := by
  refine ⟨j.chart,p,s j,?_⟩
  induction j with
  | start v t =>
    intro i h m z _
    have u := z.path.bound
    exact Paid.small (by have := degree.le X i m;omega)
  | next a v t e ih =>
    exact r ⟨a.chart,p,s a,ih⟩ (Journey.next a v t e).chart v t


theorem Passes.uniform (r : Passes) (X : Table) (M g : Nat) :
    ∃ L, 0 < L ∧ X.n ≤ L ∧ ∀ ⦃A : Table⦄ ⦃o : Nat → Nat⦄, Journey X M A o →
      ∀ ⦃i h t⦄, Zone A o X.n i h t → g ≤ h.grade A o X.n M i → t+1 ≤ i+L := by
  let D := X.n*stride X.n M
  suffices ∀ b g, D ≤ g+b →
      ∃ L, 0 < L ∧ X.n ≤ L ∧ ∀ ⦃A : Table⦄ ⦃o : Nat → Nat⦄, Journey X M A o →
        ∀ ⦃i h t⦄, Zone A o X.n i h t → g ≤ h.grade A o X.n M i → t+1 ≤ i+L from
    this D g (by omega)
  intro b
  induction b with
  | zero =>
    intro g l
    refine ⟨X.n+1,Nat.succ_pos _,Nat.le_succ _,?_⟩
    intro A o j i h t v z
    exact False.elim (Nat.not_le_of_lt (v.limit j.chart) ((by omega : D ≤ g).trans z))
  | succ b ih =>
    intro g l
    obtain ⟨L,p,x,u⟩ := ih (g+1) (by omega)
    have s : Sizes X M L g := fun ⦃_ _⦄ j ⦃_ _ _⦄ z e => u j z e
    refine ⟨(maximum D M L+1)*L+1+L,by omega,by omega,?_⟩
    intro A o j i h t v z
    have f := (Journey.source r j p x s).width v z
    exact Nat.le_trans f (show i + ((maximum D M L + 1) * L + 1) ≤ _ by omega)

theorem March.journey {s : Nat → Table} (v : March s) (l : Limited (s 0) M) (i : Nat) :
    ∃ o, Journey (s 0) M (s i) o := by
  induction i with
  | zero =>
    obtain ⟨w,_⟩ := v 0
    exact ⟨_,.start w.valid l⟩
  | succ i ih =>
    obtain ⟨o,j⟩ := ih
    obtain ⟨w,t,y⟩ := v i
    obtain ⟨p,u⟩ := y.provenance
    exact ⟨_,.next j t u (v i)⟩

theorem Passes.bounded (r : Passes) : Bounded := by
  intro s v
  obtain ⟨M,y⟩ := v.levels
  obtain ⟨L,p,_,u⟩ := r.uniform (s 0) M 0
  refine ⟨(s 0).forest.card * L,?_⟩
  intro i
  obtain ⟨o,j⟩ := v.journey (y 0) i
  exact Nat.le_trans (trees_width _ p (fun ⦃_ _⦄ e => u j (.tree e) (Nat.zero_le _)))
    (Nat.mul_le_mul_right L j.roots)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.CoreStep.roots
#print axioms OmegaY.Normalization.Scale.Table.Passes.bounded
