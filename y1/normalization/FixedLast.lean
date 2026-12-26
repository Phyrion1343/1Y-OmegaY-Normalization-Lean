import FixedPre

/-! # Failures of an old mark at the projection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

variable {w : Gate A} {plan : Plan w}
namespace Assembly
variable (h : Assembly plan S F B c) (v' : Shortest A w.a w.m w.last)
  (f : Mark A d i J r) (l : i ≤ w.a) (p' : Touch B i w.x)
include h v' f l p'
local notation "μ" => push w.a w.d

theorem face_last (b : B k q d w.x) (n : ¬B k q i w.x) :
    LastIn B i w.x ∧ ∀ ⦃K' r' y'⦄, Peak B w.x K' r' y' → y' ≤ d := by
  have y := h.segment v'
  have c := f.parent.change h.pre (Nat.lt_of_le_of_lt l w.cut)
  have z : plan.y ≤ d := by
    apply c.face_end y.peak p' b n _ h.valid
    intro t t' b' g
    by_cases s : B k q i t
    · exact .inr s
    exact .inl ((h.before_cut v' f l t' b').face g s).1
  have u := Nat.lt_of_le_of_lt z f.parent.path.lt
  have e := Nat.lt_of_lt_of_le f.parent.path.lt l
  have a' := Nat.lt_of_le_of_lt plan.top.root_le (Nat.lt_of_lt_of_le u l)
  have g : Slide B A w.a w.d (w.x+1) := (plan.exact_shift a' (fun e => by have := e.1.1;omega)).congr h.block.symm
  have z' : Touch A i (μ w.x) := by
    rw [push_right _ (Nat.le_of_lt w.cut)]
    exact h.old_path l p'
  have t := f.face z' (g.left_bit (Nat.lt_succ_self _) e b)
    (fun t => n (g.left_ref w.cut (Nat.lt_succ_self _) l (Nat.lt_of_le_of_lt (le b) e)
      w.offset t))
  rw [push_right _ (Nat.le_of_lt w.cut)] at z' t
  exact ⟨h.left_stop l z' t.1 u,fun ⦃_ _ _⦄ a => (a.unique y.peak).2.2.le.trans z⟩

theorem earlier_old (b : B k d d i) (u : i ≤ j) (e : Edge B j w.x k d)
    (s : j < plan.y) (n : ¬Top B w.x k d) :
    Edge B d i k d ∧ ¬TallAt B j k d w.x := by
  have y := h.segment v'
  have c := f.parent.change h.pre (Nat.lt_of_le_of_lt l w.cut)
  have w' := y.peak.left
  have t := ((h.pre w').mp ((y.peak.before s).mp e.bit).1)
  have j' := Nat.lt_trans s w'
  have z := (show Contains B i w.x from .inr p').earlier (.inr (touch e.bit)) u
  have a : RowAt B j k i := by
    rcases f.available w.valid (z.change h.pre.symm j') ((touch t).live w.valid) t with g|g
    · exact .inl g
    exact .inr ((h.pre j').mpr g)
  have ej := c.old_end y.peak u e a s h.valid n
  have m := h.valid.interval p' (Nat.lt_of_le_of_lt u s) (Nat.le_of_lt w')
  have a' := (h.before_cut v' f l w' m).old b u ej
  have q := (touch y.peak.bit).live h.valid
  exact ⟨Classical.byContradiction fun g => (a'.1 g).1.leaf (.inr m) q,
    fun g => (a'.2 (g.earlier h.valid s (Nat.le_of_lt w'))).1 q⟩


theorem later_old (b : B k d d i) (u : i ≤ j) (e : Edge B j w.x k d)
    (s : plan.y < j) (n : ¬Top B w.x k d) :
    Edge B d i k d ∧ ¬TallAt B j k d w.x := by
  have y := h.segment v'
  have g := Nat.lt_of_le_of_lt l w.cut
  have w' := Nat.lt_of_lt_of_le f.parent.path.lt l
  have e' := y.end_edge s e
  rw [push_left _ w'] at e'
  have t := f.old ((h.pre g).mp b)
    (Nat.le_trans u (show j ≤ μ j by unfold push;split <;>omega)) (h.old_path l p') e'
  have n' : ¬Top A w.last k d := by
    intro a
    obtain ⟨q,p⟩ := plan.top_earlier w' ((h.block (Nat.lt_succ_self _)).mp e.bit) a
    subst k;subst d;exact n ⟨_,y.peak⟩
  refine ⟨Classical.byContradiction fun z => n' (t.1 (fun m => z (m.change h.pre g))).2,?_⟩
  intro m
  obtain ⟨b0,k0,q0,v0,w0,z0,y0⟩ := m.direct h.valid
  rcases w0 with eq|a'
  · subst b0;have := e.high z0;omega
  have v1 : TallAt B j k d b0 := ⟨_,_,_,z0,y0,.inl rfl⟩
  have v2 := y.prior.move_tall a'.lt v1
  rw [push_left _ w'] at v2
  have a : Touch A (μ b0) w.last := by
    rcases Nat.lt_or_ge b0 w.a with r0|r0
    · rw [push_left _ r0];exact h.old_path (Nat.le_of_lt r0) a'
    exact (y.end_path r0).mpr a'
  exact n' (t.2 (v2.trans (.inr a))).2


theorem old_last (b : B k d d i) (u : i ≤ j) (e : Edge B j w.x k d) :
    (¬Edge B d i k d → LastIn B i w.x ∧ Top B w.x k d) ∧
    (TallAt B j k d w.x → ¬Live B w.x ∧ Top B w.x k d) := by
  have y := h.segment v'
  by_cases top : Top B w.x k d
  case neg =>
    have t : Edge B d i k d ∧ ¬TallAt B j k d w.x := by
      rcases Nat.lt_trichotomy j plan.y with z|z|z
      · exact h.earlier_old v' f l p' b u e z top
      · subst j
        obtain ⟨rfl,rfl⟩ := e.unique y.peak.edge
        exact False.elim (top ⟨_,y.peak⟩)
      exact h.later_old v' f l p' b u e z top
    exact ⟨fun z => False.elim (z t.1),fun z => False.elim (t.2 z)⟩
  refine ⟨fun z => ⟨?_,top⟩,fun _ => ⟨y.stops w.cut (Nat.le_refl _),top⟩⟩
  obtain ⟨_,g⟩ := top
  obtain ⟨e1,e2,_⟩ := g.unique y.peak
  subst k;subst d
  have s := Nat.lt_of_le_of_lt l w.cut
  have n : ¬Edge A plan.r i plan.K plan.r := fun z' => z (z'.change h.pre s)
  have n' := (h.pre s).mp b
  have t := h.old_path l p'
  have m := f.parent.path.lt
  have m' := Nat.lt_of_lt_of_le m l
  by_cases cut : plan.Cut
  · exact h.keep_cut f l t n' n rfl cut
  have a' : Slide B A w.a w.d (w.x+1) := (plan.exact_shift m' cut).congr h.block.symm
  have t' := (a'.edge (Nat.lt_succ_self _)).mpr e
  rw [push_right _ (Nat.le_of_lt w.cut),push_left _ m'] at t'
  have z' := (f.old n' (Nat.le_trans u (show j ≤ μ j by unfold push;split <;>omega)) t t').1 n
  exact h.keep_early l t z'.1 m cut (f.high_before n' n)


theorem at_last : AtDesc B d i J r w.x :=
  ⟨fun _ live => False.elim ((h.stops w.cut (Nat.le_refl _)) live),
    fun ⦃_ _⦄ => h.face_last v' f l p',
    fun ⦃_ _⦄ => h.old_last v' f l p'⟩

omit v' p' in
theorem past_cut (t' : w.x < t) (u : Touch B i t) : TailSafe B d i J r t := by
  rcases Nat.lt_or_ge t F.n with z|z
  · have := h.width.2
    have g : t = w.x+1 := by omega
    subst t
    exact h.spacer_mark z l u f
  exact h.safe_suffix f l z u

omit p' in
theorem fixed : Mark B d i J r := by
  have g := Nat.lt_of_le_of_lt l w.cut
  apply f.combine g h.pre
  · intro t b
    rcases Nat.lt_trichotomy t w.x with z|z|z
    · exact h.before_cut v' f l z b
    · subst t;exact h.at_last v' f l b
    exact (h.past_cut f l z b).1
  intro k t b e q
  rcases Nat.lt_trichotomy t w.x with z|z|z
  · exact w.pre_pass v' h.pre z _ _ _
  · subst t;exact h.shield_end v' f l ((h.pre g).mp b) e q
  exact False.elim ((h.past_cut f l z e.1.path).2 b e q)
end Assembly

end OneY.Normalization.Table
