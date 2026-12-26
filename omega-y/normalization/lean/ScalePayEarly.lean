import ScaleMoveFunds

/-!
Payment on prefixes using the invariance of all contracted addresses in an unchanged prefix.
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
theorem Clean.block (c : Clean A i h t) (b : Excess A a m x)
    (l : i ≤ a) (u : x ≤ t) (g : a = i → h.test A i m) : False := by
  obtain ⟨d,j,rfl,rfl,v⟩ := b
  exact c l u g v

theorem Gate.clean_pre (v : Shortest A w.a w.m w.last) (s : Same B A w.x)
    (l : t < w.x) : Clean B i h t :=
  fun ⦃_ _ _⦄ _ f _ z => w.past v s l z f

theorem Bar.change_cut (h : Bar) (s : Same B A x) (l : i < x) :
    h.cut A i k ↔ h.cut B i k := by
  cases h with
  | base => exact Iff.rfl
  | row K =>
    have e : TallAt A K.q K i ↔ TallAt B K.q K i :=
      ⟨fun z => z.same s l,fun z => z.same s.symm l⟩
    simp only [Bar.cut,Static,e]

theorem Strong.change (f : Strong A i h j) (s : Same B A x) (l : j < x) :
    Strong B i h j := by
  obtain ⟨_,b,z⟩ := f
  exact ⟨_,(s l).mpr b,(h.change_cut s (Nat.lt_trans (lt b) l)).mp z⟩

theorem SelectedAt.change (f : SelectedAt A i h t) (s : Same B A x) (l : t < x) :
    SelectedAt B i h t := by
  obtain ⟨_,b,z⟩ := f
  exact ⟨_,b.change s (Nat.lt_of_le_of_lt z.le l),z.change s l⟩

theorem Bar.change_allowed (f : h.allowed A i) (s : Same B A x) (l : i < x) :
    h.allowed B i := by
  cases h with
  | base => trivial
  | row K => exact ⟨(s.loc l).mpr f.1,f.2⟩

theorem Same.pre_price (s : Same B A x) (l : i < x)
    (q : ∀ j, j ≤ i → p₀ j = o j) (v : Loc A i K) :
    price B p₀ i K = price A o i K := by
  have t : K.On (Tracks A B o p₀ id i i) := by
    apply Addr.on_bound v.valid
    intro j h
    have b : j ≤ i := Nat.le_of_lt_succ (h.trans_le v.size)
    refine ⟨(q j b).symm,?_,?_⟩
    · intro e r z g
      change p₀ j ≠ p₀ r
      rw [q j b,q _ z.le]
      exact e (z.change s.symm l) g
    intro e r z g
    rw [← q j b,← q _ z.le]
    exact e (z.change s l) g
  unfold price
  rw [collapse_map t,Addr.map_id]

theorem Chart.pre_fee (v' : Chart A o n M) (s : Same B A x) (l : i < x)
    (y : Live A i) (q : ∀ j, j ≤ i → p₀ j = o j) : fee B p₀ i ≤ fee A o i := by
  rcases fee.spec B p₀ i with e|⟨d,J,u,b,e⟩
  · rw [e];exact bot_le
  have t := b.parent.change s.symm l
  have m := b.label.change s.symm l
  have g := t.path.lt
  rw [q _ (Nat.le_of_lt g),q _ (Nat.le_refl _)] at u
  obtain ⟨_,f⟩ := ((v'.tags y).above t).2 u
  obtain rfl := m.unique f.label
  rw [f.bill u,e,s.pre_price (g.trans l) (fun j p => q j (p.trans g.le)) (loc m.bit)]

theorem Chart.pre_grade (v' : Chart A o n M) (s : Same B A x) (l : i < x)
    (y : Live A i) (q : ∀ j, j ≤ i → p₀ j = o j) (u : h.allowed B i) :
    h.grade B p₀ n M i ≤ h.grade A o n M i := by
  apply grade.mono (Nat.le_of_eq (q _ (Nat.le_refl _)))
  cases h with
  | base => exact v'.pre_fee s l y q
  | row K => exact (s.pre_price l q ((s.loc l).mp u.1)).le


/-- A failure inside an existing interval has already consumed part
of the old budget. If it introduces children it must be visible among
the first L columns of the interval. -/
theorem Change.paid {h' : Bar} (z : Change A B x) (m : Chart B p₀ n M)
    (v : Chart A o n M) (l : i < x) (s : x ≤ t) (u' : x ≤ u)
    (p : Paid A o (n*stride n M) M L i h t) (y : ¬Clean A i h t)
    (f : Touch A i t) (c : Touch B i u)
    (d : degree B i u ≤ degree A i t + L + 2)
    (g : degree A i t < degree B i u → x ≤ i+L) :
    Paid B p₀ (n*stride n M) M L i h' u := by
  apply p.failed (v.depth_limit _) y d
  intro _ _
  rcases Nat.lt_or_ge (i+L) x with e|e
  · exact .inr ⟨Nat.le_of_eq (z.old.gauge e).symm,
      Nat.le_of_not_lt (fun b => Nat.not_le_of_lt e (g b))⟩
  exact .inl (z.gauge m (v.ord.interval f l s) (m.ord.interval c l u') e)

theorem Gate.before_x (v : Shortest A w.a w.m w.last) (s : Same B A w.x)
    (z : Source A o n M L g) (f : Zone B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i)
    (l : t < w.x) (q : ∀ j, j ≤ i → p₀ j = o j)
    (more : ∀ j, Contains A j i → o j = o i → LastIn A j t → LastIn B j t) :
    Paid B p₀ (n*stride n M) M L i h t := by
  have a := f.under.change s.symm l
  have u := Bar.allowed_of_valid f.valid
  have y := Nat.lt_trans f.lt l
  have p := z.back a (Bar.change_allowed u s.symm y)
    (e.trans (z.toChart.pre_grade s y (a.path.live z.ord) q u))
  apply p.project (w.clean_pre v s l)
  rw [degree.change s l]
  apply Nat.add_le_add_left
  apply allowance.carries
  intro m
  obtain ⟨K,b,r'⟩ := m.highest
  refine ⟨m.child.change s l,⟨_,b.change s l,by rw [q _ b.root_le,q _ (Nat.le_refl _)];exact r'⟩,?_⟩
  intro j v' a'
  rw [q _ v'.le,q _ (Nat.le_refl _)] at a'
  have u' := v'.change s.symm y
  exact more j u' a' (m.ends u' a')

end Table

end OmegaY.Normalization.Scale
