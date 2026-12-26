import SpliceFunds

/-! # The grade and return tests inside a projected interval -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {w : Gate A} {plan : Plan w} {h : Bar}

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
  part : Span B p₀ n i h t
  value : g ≤ h.grade B p₀ n M i
  left : w.a ≤ i
  right : t ≤ w.x
  missing : i = w.a → ¬SelectedAt A i h w.last

namespace PulledInterval
variable (p' : PulledInterval plan S F B c o p₀ n M L g i h t)
include p'
local notation "μ" => push w.a w.d

theorem seg : Segment A B w.a w.d w.x plan.K plan.r plan.y :=
  p'.asm'.segment p'.shortest

theorem before : i < w.x := Nat.lt_of_lt_of_le p'.part.lt p'.right
theorem old_path : Touch A (μ i) (μ t) :=
  (p'.seg.path p'.left p'.right).mpr p'.part.path

theorem stem : Contains B w.a i :=
  p'.new.ord.between (.inr p'.seg.root) p'.left (Nat.le_of_lt p'.before)

theorem pre : Same B A (w.a+1) := p'.seg.pre.restrict w.cut

theorem exclude (y : i = w.a) (v : A k q i w.anchor) : ¬ h.cut B i k q :=
  fun f => p'.missing y (SelectedAt.along
    (Strong.under ⟨_,_,v,(h.change_cut p'.seg.pre.symm p'.before).mp f⟩)
    (.inr p'.seg.target))

theorem no_base (v : h = .base) : w.a < i := by
  apply Nat.lt_of_le_of_ne p'.left
  intro e
  exact p'.missing e.symm (by rw [← e,v];exact (Span.tree (o:=o) (n:=n) plan.throughX).under)

theorem clean : Clean B i h t := by
  intro r d j l u f y
  have z := p'.right
  have g := y.start
  have a := p'.asm'.block
  have bad := y.change (a.symm.restrict (by omega))
  apply plan.clean p'.shortest (p'.left.trans l) _ bad
  intro e k q b
  have v : i = w.a := by have := p'.left;omega
  have b' := (w.start (Nat.lt_succ_of_lt w.axis)).mpr b
  rw [← v] at b'
  have m := p'.exclude v b'
  have h' := f (by omega)
  rw [v] at h'
  have x : RowAt plan.F w.a k q := (at_row b).change plan.same w.cut
  cases h with
  | base => exact False.elim (m trivial)
  | row K g' =>
    change B K g' w.a (r+d) at h'
    change ¬(K < k ∨ K = k ∧ (g' < q ∨ g' = q ∧ _)) at m
    exact x.down ((a (by omega)).mp h') (by omega)


theorem tag_le (j' : j ≤ w.x) : p₀ j ≤ o (μ j) := by
  rcases Nat.lt_trichotomy j w.a with l|l|l
  · rw [push_left _ l,p'.labels.left _ (Nat.le_of_lt l)]
  · subst j;rw [push_base,p'.labels.left _ (Nat.le_refl _)]
    exact p'.old.tags.along w.valid (.inr p'.seg.stem) (p'.seg.target.live w.valid)
  rw [p'.labels.right j l j']

theorem fee_le (v : w.a < i) : fee B p₀ n i ≤ fee A o n (μ i) := by
  rcases fee.spec B p₀ n i with z|⟨d,K,r,e,m,z⟩
  · rw [z];exact Nat.zero_le _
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
  exact price.mono (p'.tag_le (by have := le m.label.bit;omega))

theorem price_le : h.rate B p₀ n i ≤ (h.map μ).rate A o n (μ i) := by
  cases h with
  | base => exact p'.fee_le (p'.no_base rfl)
  | row K q =>
    have r : RowAt B i K q := p'.part.valid.1
    exact price.mono (p'.tag_le (r.le.trans (Nat.le_of_lt p'.before)))

theorem grade_le : g ≤ (h.map μ).grade A o n M (μ i) :=
  p'.value.trans (grade.mono (p'.tag_le (Nat.le_of_lt p'.before)) p'.price_le)

theorem allowed : (h.map μ).allowed A (μ i) := by
  cases h with
  | base => trivial
  | row K q =>
    have r : RowAt B i K q := p'.part.valid.1
    change RowAt A (μ i) K (μ q)
    exact r.imp (fun h => congrArg μ h) (shift_image p'.seg.prior p'.before).mpr

theorem raise_cut (e : h.cut B i k q) : (h.map μ).cut A (μ i) k (μ q) := by
  cases h with
  | base => trivial
  | row K r =>
    have f := p'.seg.prior.static (K:=K) (r:=r) p'.left p'.before w.valid p'.pre.symm p'.stem
    unfold Static at f
    have y := not_iff_not.mpr f;rw [not_not,not_not] at y
    simpa only [Bar.map,Bar.cut,y,push_less,push_inj] using e

theorem earlier_strong (a : b < w.x) (z : Strong B i h b) :
    Strong A (μ i) (h.map μ) (μ b) := by
  obtain ⟨_,_,e,v⟩ := z
  exact ⟨_,_,(shift_image p'.seg.prior a).mpr e,p'.raise_cut v⟩
end PulledInterval

end OneY.Normalization.Table
