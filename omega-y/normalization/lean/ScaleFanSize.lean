import ScaleScore

/-!
Width in terms of child counts and maximum child size. The external ancestor depth is bounded by the grades.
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

noncomputable section
open Finset
open scoped Classical

def fore (A : Table) (i : Nat) := (range i).filter (fun j => Touch A j i)
def depth (A : Table) (i : Nat) := (fore A i).card

theorem mem_fore : j ∈ A.fore i ↔ Touch A j i := by
  simp only [fore,mem_filter,mem_range]
  exact ⟨And.right,fun f => ⟨f.lt,f⟩⟩

theorem BelowCol.deeper (v : Touch A i j) : depth A i < depth A j := by
  apply card_lt_card
  exact ⟨fun _ u => mem_fore.mpr ((mem_fore.mp u).trans v),
    fun b => Nat.lt_irrefl _ (mem_fore.mp (b (mem_fore.mpr v))).lt⟩

theorem Contains.deeper (v : Contains A i j) : depth A i ≤ depth A j :=
  v.elim (fun e => Nat.le_of_eq (congrArg _ e)) fun u => Nat.le_of_lt u.deeper

theorem ancestors_lt (v : Touch A i t) (u : Touch A j t) :
    depth A i < depth A j ↔ i < j := by
  constructor
  · exact fun l => Nat.lt_of_not_le (fun g =>
      Nat.not_le_of_lt l (((show Contains A j t from .inr u).earlier (.inr v) g).deeper))
  exact fun b => (v.earlier u b).deeper

theorem Chart.depth_limit (v' : Chart A o n M) (i : Nat) :
    A.depth i ≤ n * stride n M := by
  rw [← card_range (n * stride n M)]
  apply card_le_card_of_injOn (treeGrade A o n M)
  · intro j l
    exact mem_range.mpr (v'.tree_limit ((mem_fore.mp l).live v'.ord))
  intro j u k w e
  have b := mem_fore.mp u
  have c := mem_fore.mp w
  rcases Nat.lt_trichotomy j k with h|h|h
  · exact False.elim (Nat.ne_of_lt (v'.asc (b.earlier c h) (c.live v'.ord)) e)
  · exact h
  exact False.elim (Nat.ne_of_lt (v'.asc (c.earlier b h) (b.live v'.ord)) e.symm)

theorem Same.depth (h : Same B A t) (l : i < t) : B.depth i = A.depth i := by
  suffices B.fore i = A.fore i from congrArg Finset.card this
  ext j;rw [mem_fore,mem_fore]
  exact ⟨fun b => b.change h.symm l,fun b => b.change h l⟩

theorem Ins.kept (v' : Ins A B a L) (h : Touch B j (push a L i)) :
    push a L (pull a L j) = j := by
  obtain ⟨_,b⟩ := h
  exact v'.free.undo b

theorem Ins.preimage (v' : Ins A B a L) (h : Touch B j (push a L i)) :
    Touch A (pull a L j) i := by
  apply v'.paths.mp
  rwa [v'.kept h]

theorem Ins.depth (v' : Ins A B a L) (i : Nat) :
    B.depth (push a L i) = A.depth i := by
  apply Nat.le_antisymm
  · apply card_le_card_of_injOn (pull a L)
    · intro j h
      exact mem_fore.mpr (v'.preimage (mem_fore.mp h))
    intro j b k c e
    have := congrArg (push a L) e
    rwa [v'.kept (mem_fore.mp b),v'.kept (mem_fore.mp c)] at this
  apply card_le_card_of_injOn (push a L)
  · intro j b
    exact mem_fore.mpr (v'.paths.mpr (mem_fore.mp b))
  exact fun _ _ _ _ e => (pushMono _ _).injective e
end

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Chart.depth_limit
