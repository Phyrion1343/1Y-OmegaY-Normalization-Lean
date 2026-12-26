import ScalePut

/-!
Comparison at a fixed column width. Transitivity and antisymmetry
use only the rightmost differing position, even for arbitrary sets
of addresses.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


theorem max_on {α : Type} [LinearOrder α] {s : Set α}
    (f : s.Finite) (n : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, j ≤ i := by
  classical
  obtain ⟨j,h⟩ := n
  obtain ⟨i,e,k⟩ := f.toFinset.exists_max_image id ⟨j,f.mem_toFinset.mpr h⟩
  exact ⟨i,f.mem_toFinset.mp e,fun r g => k r (f.mem_toFinset.mpr g)⟩

theorem last_on {P : ℕ → Prop} {i : ℕ} (l : ∃ j, j < i ∧ P j) :
    ∃ j, j < i ∧ P j ∧ ∀ k, k < i → P k → k ≤ j := by
  let s := {j | j < i ∧ P j}
  have fs : s.Finite := (Set.finite_Iio i).subset fun _ h => h.1
  obtain ⟨j,⟨e,p⟩,f⟩ := max_on fs l
  exact ⟨j,e,p,fun k g h => f k ⟨g,h⟩⟩

variable {U V W : Column} {i j r : ℕ}

def Agree (U V : Column) (i : ℕ) : Prop :=
  ∀ ⦃h r⦄, r < i → (U h r ↔ V h r)
def Earlier (U V : Column) (i : ℕ) : Prop :=
  Dom U V i ∧ ¬ Agree U V i

theorem Dom.refl (U : Column) (i : ℕ) : Dom U U i :=
  fun ⦃_ _⦄ _ p q => (q p).elim

theorem Agree.refl (U : Column) (i : ℕ) : Agree U U i :=
  fun ⦃_ _⦄ _ => Iff.rfl

theorem Agree.symm (e : Agree U V i) : Agree V U i :=
  fun ⦃_ _⦄ l => (e l).symm

theorem Agree.trans (e : Agree U V i) (f : Agree V W i) : Agree U W i :=
  fun ⦃_ _⦄ l => (e l).trans (f l)

theorem Agree.restrict (e : Agree U V i) (l : j ≤ i) : Agree U V j :=
  fun ⦃_ _⦄ t => e (t.trans_le l)

theorem Agree.dom (e : Agree U V i) : Dom U V i :=
  fun ⦃_ _⦄ l p q => (q ((e l).mp p)).elim

theorem Dom.trans (u : Dom U V i) (v : Dom V W i) : Dom U W i := by
  let P := fun t => ∃ h, (U h t ∧ ¬ V h t) ∨ (V h t ∧ ¬ W h t)
  intro r h k s m
  have init : P r := by
    by_cases o : V h r
    · exact ⟨h,.inr ⟨o,m⟩⟩
    exact ⟨h,.inl ⟨s,o⟩⟩
  obtain ⟨b,l,⟨g,t⟩,f⟩ := last_on (P:=P) ⟨r,k,init⟩
  have rb := f r k init
  rcases t with ⟨a,e⟩|⟨a,e⟩
  · obtain ⟨x,y,p,q,d,z⟩ := u l a e
    refine ⟨x,y,rb.trans_lt p,q,?_,z⟩
    exact Classical.byContradiction fun w => p.not_ge (f x q ⟨y,.inr ⟨d,w⟩⟩)
  obtain ⟨x,y,p,q,d,z⟩ := v l a e
  exact ⟨x,y,rb.trans_lt p,q,d,fun b => p.not_ge (f x q ⟨y,.inl ⟨b,z⟩⟩)⟩

theorem Dom.antisymm (u : Dom U V i) (v : Dom V U i) : Agree U V i := by
  let P := fun t => ∃ h, (U h t ∧ ¬ V h t) ∨ (V h t ∧ ¬ U h t)
  have no : ¬ ∃ t, t < i ∧ P t := by
    intro ex
    obtain ⟨b,l,⟨g,t⟩,f⟩ := last_on (P:=P) ex
    rcases t with ⟨a,e⟩|⟨a,e⟩
    · obtain ⟨x,y,p,q,d,z⟩ := u l a e
      exact p.not_ge (f x q ⟨y,.inr ⟨d,z⟩⟩)
    obtain ⟨x,y,p,q,d,z⟩ := v l a e
    exact p.not_ge (f x q ⟨y,.inl ⟨d,z⟩⟩)
  intro h r l
  exact ⟨fun a => Classical.byContradiction fun z => no ⟨r,l,h,.inl ⟨a,z⟩⟩,
    fun a => Classical.byContradiction fun z => no ⟨r,l,h,.inr ⟨a,z⟩⟩⟩

theorem Earlier.not_ge (e : Earlier U V i) : ¬ Dom V U i :=
  fun g => e.2 (e.1.antisymm g)

theorem Earlier.of_not_ge (e : Dom U V i) (f : ¬ Dom V U i) : Earlier U V i :=
  ⟨e,fun g => f g.symm.dom⟩

theorem Earlier.trans_dom (e : Earlier U V i) (f : Dom V W i) : Earlier U W i :=
  .of_not_ge (e.1.trans f) fun b => e.not_ge (f.trans b)

theorem Dom.trans_earlier (e : Dom U V i) (f : Earlier V W i) : Earlier U W i :=
  .of_not_ge (e.trans f.1) fun b => f.not_ge (b.trans e)

theorem Earlier.trans (e : Earlier U V i) (f : Earlier V W i) : Earlier U W i :=
  e.trans_dom f.1


theorem Earlier.witness (e : Earlier U V i) :
    ∃ r h, r < i ∧ V h r ∧ ¬ U h r ∧
      ∀ t, r < t → t < i → ∀ g, U g t ↔ V g t := by
  let P := fun s => ∃ u, V u s ∧ ¬ U u s
  have ex : ∃ s, s < i ∧ P s := by
    by_contra! n
    apply e.not_ge
    intro r h l p y
    exact (n r l ⟨h,p,y⟩).elim
  obtain ⟨b,b',⟨u,x,y⟩,mx⟩ := last_on (P:=P) ex
  refine ⟨b,u,b',x,y,?_⟩
  intro r br ri g
  constructor
  · intro a
    by_contra t
    obtain ⟨s,z,rs,si,d,q⟩ := e.1 ri a t
    exact (br.trans rs).not_ge (mx s si ⟨z,d,q⟩)
  exact fun p => Classical.byContradiction fun q => br.not_ge (mx r ri ⟨g,p,q⟩)

theorem Fits.incomparable {A : Bits} {x y : ℕ} {h g : Addr}
    (u : Fits A x U) (v : Fits A y V)
    (a : U h i) (b : ¬ V h i) (c : V g i) (d : ¬ U g i) : False := by
  rcases le_total h g with l|l
  · exact b (v.lower c (u.shape a).1 l)
  exact d (u.lower a (v.shape c).1 l)

theorem Fits.total {A : Bits} {x y : ℕ}
    (u : Fits A x U) (v : Fits A y V) (i : ℕ) : Dom U V i ∨ Dom V U i := by
  by_cases f : Dom U V i
  · exact .inl f
  right
  unfold Dom at f
  push Not at f
  obtain ⟨r,h,l,a,b,z⟩ := f
  intro s g e m n
  refine ⟨r,h,?_,l,a,b⟩
  rcases lt_trichotomy s r with t|rfl|t
  · exact t
  · exact (u.incomparable v a b m n).elim
  exact (n (z s g t e m)).elim

end OmegaY.Normalization.Scale
