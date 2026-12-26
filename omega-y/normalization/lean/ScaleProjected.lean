import ScaleLabelOrder

/-!
Intervals pulled through a projection. The first column is used only if its old distinguished branch fails the threshold.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}
variable {w : Gate A} {plan : Plan w}
/-- The intervals that are read from the translated block. If the
initial column is the anchor itself, its old distinguished branch
must have failed the threshold. -/
structure PulledInterval (plan : Plan w) (S F B : Table) (c : Nat) (o p₀ : Nat → Nat)
    (n M L g i : Nat) (h : Bar) (t : Nat) : Prop where
  old : Source A o n M L g
  new : Chart B p₀ n M
  shortest : Shortest A w.a w.m w.last
  asm' : Assembly plan S F B c
  labels : Labels w o p₀
  part : Zone B p₀ n i h t
  value : g ≤ h.grade B p₀ n M i
  left : w.a ≤ i
  right : t ≤ w.x
  missing : i = w.a → ¬SelectedAt A i h w.last

namespace PulledInterval
variable (p' : PulledInterval plan S F B c o p₀ n M L g i h t)
include p'
local notation "μ" => push w.a w.d

theorem seg : Segment A B w.a w.d w.x plan.K plan.y :=
  p'.asm'.segment p'.shortest

theorem before : i < w.x := Nat.lt_of_lt_of_le p'.part.lt p'.right
theorem old_path : Touch A (μ i) (μ t) :=
  (p'.seg.path p'.left p'.right).mpr p'.part.path

theorem stem : Contains B w.a i :=
  p'.new.ord.between (.inr p'.seg.root) p'.left (Nat.le_of_lt p'.before)

theorem pre : Same B A (w.a+1) := p'.seg.pre.restrict w.cut

theorem exclude (y : i = w.a) (v : A k i w.anchor) : ¬ h.cut B i k :=
  fun f => p'.missing y (SelectedAt.along
    (Strong.under ⟨_,v,(h.change_cut p'.seg.pre.symm p'.before).mp f⟩)
    (.inr p'.seg.target))

theorem no_base (v : h = .base) : w.a < i := by
  apply Nat.lt_of_le_of_ne p'.left
  intro e
  exact p'.missing e.symm (by rw [← e,v];exact (Zone.tree (o:=o) (n:=n) plan.throughX).under)

theorem clean : Clean B i h t := by
  intro r d j l u f y
  have z := p'.right
  have g := y.start
  have a := p'.asm'.block
  have bad := y.change (a.symm.restrict (by omega))
  apply plan.clean p'.shortest (p'.left.trans l) _ bad
  intro e k b
  have v : i = w.a := by have := p'.left;omega
  have b' := (w.start (Nat.lt_succ_of_lt w.axis)).mpr b
  rw [← v] at b'
  have m := p'.exclude v b'
  have h' := f (by omega)
  rw [v] at h'
  have x : Loc plan.F w.a k := (plan.same.loc w.cut).mpr (loc b)
  cases h with
  | base => exact False.elim (m trivial)
  | row K =>
    change B K w.a (r+d) at h'
    change ¬(K < k ∨ K = k ∧ _) at m
    exact lower ((a (by omega)).mp h') x (le_of_not_gt fun y => m (.inl y))

theorem tag_le (j' : j ≤ w.x) : p₀ j ≤ o (μ j) := by
  rcases Nat.lt_trichotomy j w.a with l|l|l
  · rw [push_left l,p'.labels.left _ (Nat.le_of_lt l)]
  · subst j;rw [push_at,p'.labels.left _ (Nat.le_refl _)]
    exact p'.old.tags.along w.valid (.inr p'.seg.stem) (p'.seg.target.live w.valid)
  rw [p'.labels.right j l j']

theorem rises (t' : d ≤ i) (c' : Contains B w.a d) (live : Live A (μ d)) :
    Rises B A p₀ o (μ) d (μ d) := by
  have l := t'.trans_lt p'.before
  have sub := (p'.seg.prior.path' l).mpr c'
  rw [push_at] at sub
  have a : Contains A w.a (μ d) := Contains.trans (.inr p'.seg.stem) sub
  have m (q : ℕ) (y : q ≤ d) := p'.tag_le (y.trans l.le)
  have e (q : ℕ) (y : q ≤ d) (ne : q ≠ w.a) : o (μ q) = p₀ q := by
    rcases lt_or_gt_of_ne ne with u|u
    · rw [push_left u,p'.labels.left _ u.le]
    exact (p'.labels.right _ u (y.trans l.le)).symm
  refine ⟨fun ⦃q⦄ y => m _ y.le,?_,?_⟩
  · intro q y k r z g eq
    by_cases u : r = w.a
    · subst r
      apply k a (by rw [push_left g];exact g)
      rw [push_left g,← p'.labels.left q g.le,eq,p'.labels.left _ le_rfl]
    have j := (p'.seg.prior.path' l).mpr z
    have t := (p'.seg.prior.path' l).mpr y
    have h' := p'.old.tags.along w.valid (t.earlier j (push_order.mpr g.le)) (j.live w.valid live)
    exact k j (push_less.mpr g) (le_antisymm h' (by rw [e _ z.le u,← eq];exact m _ y.le))
  intro q y eq k r z g h'
  by_cases u : w.a ≤ r ∧ r ≤ w.a+w.d
  · have p : q < w.a := by
      by_contra! b'
      rw [push_right b'] at g;omega
    have t := p'.old.tags.along w.valid (a.earlier z u.1) (z.live w.valid live)
    have y' := p'.old.tags.along w.valid ((p'.seg.prior.path' l).mpr y |>.earlier a
      (by rw [push_left p];exact p.le)) (a.live w.valid live)
    exact k c' p (by rw [eq,p'.labels.left _ le_rfl];exact le_antisymm y' (t.trans h'.ge))
  rcases lt_or_ge r w.a with v|v
  · have f := (p'.seg.prior.path' l (i:=r)).mp (by rw [push_left v];exact z)
    exact k f (push_less.mp (by rw [push_left v];exact g))
      (by rw [eq,h',p'.labels.left _ v.le])
  obtain ⟨r,rfl⟩ := push_onto (j:=r) w.d (le_refl w.a) (by rw [push_at];omega)
  have f := (p'.seg.prior.path' l).mp z
  exact k f (push_less.mp g) (by rw [eq,h',e _ f.le (by rintro rfl;rw [push_at] at u;omega)])
theorem fee_le (v : w.a < i) : fee B p₀ i ≤ fee A o (μ i) := by
  rcases fee.spec B p₀ i with z|⟨d,K,e,m,z⟩
  · rw [z];exact bot_le
  have f := m.parent
  have d' := f.path.lt
  have j : w.a ≤ d := Nat.le_of_not_lt (fun b => f.last b (p'.stem.to_touch v))
  have g := p'.before
  have s := (p'.seg.branch j (Nat.le_of_lt g)).mpr f
  have y := p'.old_path.live w.valid
  have b := (p'.seg.prior.edge g).mpr m.label
  have q := p'.old.tags.along w.valid (.inr s.path) y
  have u := p'.tag_le (by omega : d ≤ w.x)
  rw [p'.labels.right i v (Nat.le_of_lt g)] at e
  rw [z,p'.old.toChart.fee_from y s b (by omega)]
  have a := p'.new.ord.between p'.stem j d'.le
  exact (p'.rises d'.le a (s.path.live w.valid)).price_le p'.new
    (f.path.live p'.new.ord) (loc m.label.bit)

theorem price_le : h.rate B p₀ n i ≤ (h.map (μ)).rate A o n (μ i) := by
  cases h with
  | base => exact p'.fee_le (p'.no_base rfl)
  | row K =>
    exact (p'.rises le_rfl p'.stem (p'.old_path.live w.valid)).price_le
      p'.new (p'.part.path.live p'.new.ord) p'.part.valid.1.1

theorem grade_le : g ≤ (h.map (μ)).grade A o n M (μ i) :=
  p'.value.trans (grade.mono (p'.tag_le (Nat.le_of_lt p'.before)) p'.price_le)

theorem allowed : (h.map (μ)).allowed A (μ i) := by
  cases h with
  | base => trivial
  | row K =>
    have x := p'.part.valid.1
    refine ⟨p'.seg.prior.loc_map p'.before x.1,?_⟩
    simp only [Admissible,Addr.q_map x.1.pos,Addr.deg_map,(pushMono w.a w.d).injective.eq_iff]
    exact x.2

theorem raise_cut (e : h.cut B i k) : (h.map (μ)).cut A (μ i) (k.map (μ)) := by
  cases h with
  | base => trivial
  | row K =>
    have x := p'.part.valid.1.1
    have f := p'.seg.prior.static p'.left p'.before w.valid p'.pre.symm p'.stem x.valid x.pos
    have u := shiftMono w.a w.d
    simpa only [Bar.map,Bar.cut,u.lt_iff_lt,u.injective.eq_iff,f] using e

theorem earlier_strong (a : b < w.x) (z : Strong B i h b) :
    Strong A (μ i) (h.map (μ)) (μ b) := by
  obtain ⟨_,e,v⟩ := z
  exact ⟨_,p'.seg.prior.carry a e,p'.raise_cut v⟩

end PulledInterval

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.PulledInterval.grade_le
