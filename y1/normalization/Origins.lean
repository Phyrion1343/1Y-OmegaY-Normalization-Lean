import Independent
import SplitStrength

/-! # Origins and the deletion of independent siblings -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

/-- Only non-leaves can be the root of a nontrivial interval.
The values of the origin function on leaves are immaterial. -/
structure TaggedAt (A : Table) (o : Nat → Nat) (n i : Nat) : Prop where
  bound : o i < n
  above : ∀ ⦃d⦄, Child A d i → o d ≤ o i ∧
    (o d = o i → ∃ J r, Mark A d i J r)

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

theorem back_tag (v : Ins A B m L) (l : m ≤ i) (h : TaggedAt B o n (μ i)) :
    TaggedAt A (fun j => o (μ j)) n i := by
  refine ⟨h.bound,?_⟩
  intro d b
  have y := h.above (v.child.mpr b)
  refine ⟨y.1,?_⟩
  intro eq
  obtain ⟨J,r,u⟩ := y.2 eq
  obtain ⟨t,e⟩ : ∃ t, r = μ t := ⟨_,(v.free.undo (root u.label.bit)).symm⟩
  subst r
  exact ⟨_,_,v.mark_back l u⟩

theorem next_tag (v : Ins A B m L) (l : m ≤ i) (h : TaggedAt A o n i)
    (y : p' (μ i) = o i) (g : ∀ ⦃d⦄, Child A d i → p' (μ d) = o d) :
    TaggedAt B p' n (μ i) := by
  refine ⟨by rw [y];exact h.bound,?_⟩
  intro d b
  obtain ⟨e,f⟩ : ∃ e, d = μ e := by
    obtain ⟨_,_,t⟩ := b.path;exact ⟨_,(v.free.undo t).symm⟩
  subst d
  have u := v.child.mp b
  rw [g u,y]
  have w := h.above u
  refine ⟨w.1,?_⟩
  intro eq
  obtain ⟨_,_,t⟩ := w.2 eq
  exact ⟨_,_,v.mark_forward l t⟩

theorem shrunk (v : Ins A B m L) (w : Ordered B) (u : Live A i) : Live B (μ i) :=
  (v.paths.mpr u).live w

theorem last_back (v : Ins A B m L) (w : Ordered B) (l : i ≤ j)
    (z : LastIn B (μ i) (μ j)) : LastIn A i j :=
  fun b => z (w.interval (v.paths.mpr b) (Nat.lt_succ_of_le (push_mono _ _ l))
    (push_strict _ _ (Nat.lt_succ_self _)))
end Ins

namespace Ins
variable (h : Ins A B m L)
include h
local notation "μ" => push m L
theorem mark_cut (o : Ordered B) (z : Mark B (μ d) (μ i) J (μ r)) (s : Shields A d i) : Mark A d i J r := by
  refine ⟨h.child.mp z.parent,h.edge.mp z.label,h.static.mp z.quiet,?_,?_,?_,s⟩
  · intro b c v
    have u := z.grows (h.child.mpr c) (h.shrunk o v)
    rw [push_renew] at u
    exact h.tall_at.mp u
  · intro t k q w b g
    have u := z.face (h.paths.mpr w) (h.rel.mpr b) (fun e => g (h.rel.mp e))
    refine ⟨h.last_back o (Nat.le_of_lt w.lt) u.1,?_⟩
    intro K p y e
    exact push_order.mp (u.2 (h.peaks.mpr e))
  · intro k j t b v w e
    have q := z.old (h.rel.mpr b) (push_mono m L v) (h.paths.mpr w) (h.edge.mpr e)
    constructor
    · intro u
      obtain ⟨a,y0⟩ := q.1 (fun v => u (h.edge.mp v))
      exact ⟨h.last_back o (Nat.le_of_lt w.lt) a,h.tops.mp y0⟩
    intro f
    obtain ⟨a,y0⟩ := q.2 (h.tall_at.mpr f)
    exact ⟨fun v => a (h.shrunk o v),h.tops.mp y0⟩

end Ins

theorem Passed.regular (v : Regular (A.take (t+1))) (i K q : Nat) : Passed A i K q t :=
  fun ⦃_ _ _⦄ _ u _ z => v (z.change ((take_same _ _).restrict (Nat.succ_le_succ u)))

theorem Passed.restrict (v : Passed A i K q t) (l : j ≤ t) : Passed A i K q j :=
  fun ⦃_ _ _⦄ b u => v b (Nat.le_trans u l)

theorem Passed.change (v : Passed A i K q t) (y : Same B A (t+1)) : Passed B i K q t := by
  intro r d j l z e b
  have s := b.start
  exact v l z (fun f => (y (by omega)).mp (e f))
    (b.change (y.symm.restrict (by omega)))
variable {w : Gate A}

theorem Gate.pre_pass (v : Shortest A w.a w.m w.last) (s : Same B A w.x)
    (l : t < w.x) (i K q : Nat) : Passed B i K q t := by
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
    obtain ⟨J,r,f⟩ := a'.2 eq
    obtain ⟨r,rfl⟩ : ∃ t, r = push w.a w.d t :=
      ⟨_,(b.free.undo (Table.root f.label.bit)).symm⟩
    refine ⟨_,_,b.mark_cut w.valid f ?_⟩
    intro k t a t' p
    rcases Nat.lt_or_ge t w.x with lt'|lt'
    · exact Gate.pre_pass v g.old lt' _ _ _
    have z' := Nat.le_trans (Nat.le_of_lt w.cut) lt'
    have z'' := f.shield (b.rel.mpr a) ((b.end_at z').mpr t') (b.tops.mpr p)
    rw [push_left _ l,push_right _ z'] at z''
    exact False.elim (z''.block w.excess (Nat.le_of_lt l)
      (Nat.add_le_add_right lt' _) (fun h => False.elim (Nat.ne_of_lt l h.symm)))
  exact b.back_tag l y

end OneY.Normalization.Table
