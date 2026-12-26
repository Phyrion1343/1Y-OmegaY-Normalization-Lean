import ScaleRoutes

/-!
Sources and inheritance across deletion of a sibling segment.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w L : Nat}
  {K J H P k l : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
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

/-- Only non-leaves can be the root of a nontrivial interval.
The values of the origin function on leaves are immaterial. -/
structure TaggedAt (A : Table) (o : Nat → Nat) (n i : Nat) : Prop where
  bound : o i < n
  above : ∀ ⦃d⦄, Child A d i → o d ≤ o i ∧
    (o d = o i → ∃ J, Mark A d i J)

def Tagged (A : Table) (o : Nat → Nat) (n : Nat) :=
  ∀ ⦃i⦄, Live A i → TaggedAt A o n i

variable {o p' : Nat → Nat}

theorem Tagged.initial (A : Table) : Tagged A id A.n := by
  intro i h
  exact ⟨Nat.lt_trans h.lt h.bound,fun ⦃d⦄ c =>
    ⟨Nat.le_of_lt c.path.lt,fun t => False.elim (Nat.ne_of_lt c.path.lt t)⟩⟩

theorem Tagged.along (h : Tagged A o n) (w : Ordered A) (c : Contains A i j)
    (l : Live A j) : o i ≤ o j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases c with rfl|c
    · exact Nat.le_refl _
    obtain ⟨d,hd,b,top⟩ := finite_pick (fun d => Touch A d j) j ⟨i,c.lt,c⟩
    have v : Child A d j := ⟨b,fun l t => Nat.not_le_of_lt l (top _ t.lt t)⟩
    have e : Contains A i d := (show Contains A i j from .inr c).earlier (.inr b) (top _ c.lt c)
    exact Nat.le_trans (ih d hd e (b.live w)) ((h l).above v).1

theorem TaggedAt.adjust (h : TaggedAt A o n i) (e : p' i = o i)
    (f : ∀ ⦃d⦄, Child A d i → p' d = o d) : TaggedAt A p' n i := by
  refine ⟨by rw [e];exact h.bound,?_⟩
  intro d c;rw [e,f c];exact h.above c

namespace Ins
local notation "μ" => push m L

theorem back_tag (v : Ins A B m L) (ord : B.Ordered) (l : m ≤ i) (h : TaggedAt B o n (μ i)) :
    TaggedAt A (fun j => o (μ j)) n i := by
  refine ⟨h.bound,?_⟩
  intro d b
  have y := h.above (v.child.mpr b)
  refine ⟨y.1,?_⟩
  intro eq
  obtain ⟨J,u⟩ := y.2 eq
  obtain ⟨r,rfl,_⟩ := v.project_bit u.label.bit
  exact ⟨_,v.mark_back ord l u⟩

theorem next_tag (v : Ins A B m L) (l : m ≤ i) (h : TaggedAt A o n i)
    (y : p' (μ i) = o i) (g : ∀ ⦃d⦄, Child A d i → p' (μ d) = o d) :
    TaggedAt B p' n (μ i) := by
  refine ⟨by rw [y];exact h.bound,?_⟩
  intro d b
  obtain ⟨e,f⟩ : ∃ e, d = μ e := by
    obtain ⟨_,t⟩ := b.path;exact ⟨_,(v.free.undo t).symm⟩
  subst d
  have u := v.child.mp b
  rw [g u,y]
  have w := h.above u
  refine ⟨w.1,?_⟩
  intro eq
  obtain ⟨_,t⟩ := w.2 eq
  exact ⟨_,v.mark_forward l t⟩
end Ins

theorem Passed.regular (v : Regular (A.take (t+1))) (i : Nat) (K : Addr) : Passed A i K t :=
  fun ⦃_ _ _⦄ _ u _ z => v (z.change ((take_same _ _).restrict (Nat.succ_le_succ u)))

theorem Passed.restrict (v : Passed A i K t) (l : j ≤ t) : Passed A i K j :=
  fun ⦃_ _ _⦄ b u => v b (Nat.le_trans u l)

theorem Passed.change (v : Passed A i K t) (y : Same B A (t+1)) : Passed B i K t := by
  intro r d j l z e b
  have s := b.start
  exact v l z (fun f => (y (by omega)).mp (e f))
    (b.change (y.symm.restrict (by omega)))
variable {w : Gate A}

theorem Gate.pre_pass (v : Shortest A w.a w.m w.last) (s : Same B A w.x)
    (l : t < w.x) (i : Nat) (K : Addr) : Passed B i K t := by
  apply Passed.change _ (s.restrict l)
  intro r d j _ e _ u
  have h := w.current
  exact v.prior.block (by omega) u

theorem Gate.past (v : Shortest A w.a w.m w.last) (s : Same B A w.x)
    (l : t < w.x) (h : Over B a d j) (u : j+d ≤ t) : False := by
  have z := w.current
  exact v.prior.block (by omega) (h.change (s.symm.restrict (by omega)))

theorem Gate.independent_tag (v : Shortest A w.a w.m w.last)
    (e : ¬ w.Active) (b : Ins B A w.a w.d) (tags : Tagged A o n) :
    Tagged B (fun t => o (push w.a w.d t)) n := by
  obtain ⟨F,z,g⟩ := w.independent e
  have q := b.original z
  subst F
  intro i u
  have y := tags (b.shrunk w.valid u)
  rcases Nat.lt_or_ge i w.a with l|l
  · refine ⟨y.bound,?_⟩
    intro d h
    have a' := y.above (b.child.mpr h)
    refine ⟨a'.1,?_⟩
    intro eq
    obtain ⟨J,f⟩ := a'.2 eq
    obtain ⟨_,rfl,_⟩ := b.project_bit f.label.bit
    refine ⟨_,b.mark_cut w.valid f ?_⟩
    intro k t a t' p
    rcases Nat.lt_or_ge t w.x with lt'|lt'
    · exact Gate.pre_pass v g.old lt' _ _
    have z' := Nat.le_trans (Nat.le_of_lt w.cut) lt'
    have z'' := f.shield (P:=k.map (push w.a w.d)) (b.rel.mpr a) ((b.end_at z').mpr t') (b.tops.mpr p)
    rw [push_left l,push_right z'] at z''
    exact False.elim (z''.block w.excess (Nat.le_of_lt l)
      (Nat.add_le_add_right lt' _) (fun h => False.elim (Nat.ne_of_lt l h.symm)))
  exact b.back_tag w.valid l y

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Gate.independent_tag
