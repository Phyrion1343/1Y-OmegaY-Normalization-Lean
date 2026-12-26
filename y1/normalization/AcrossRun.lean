import Forest

/-! # Reduction to one-step transfer of the interval estimates -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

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
      ∀ ⦃i h t⦄, Span A o X.n i h t → g ≤ h.grade A o X.n M i → t+1 ≤ i+L := by
  let D := X.n*stride X.n M
  suffices ∀ b g, D ≤ g+b →
      ∃ L, 0 < L ∧ X.n ≤ L ∧ ∀ ⦃A : Table⦄ ⦃o : Nat → Nat⦄, Journey X M A o →
        ∀ ⦃i h t⦄, Span A o X.n i h t → g ≤ h.grade A o X.n M i → t+1 ≤ i+L from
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

end OneY.Normalization.Table
