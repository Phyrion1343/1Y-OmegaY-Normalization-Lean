import EndStay

/-! # Old marks before the terminal column -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem Mark.high_before (f : Mark A d i J r) (b : A k d d i) (n : ¬Edge A d i k d) :
    HighAt A d k i := by
  by_cases y : k < J
  · exact high_iff_tall.mpr ⟨_,_,_,f.label.bit,.inl y,.inl rfl⟩
  have := le f.label.bit
  exact False.elim (n ⟨b,fun ⦃_ _⦄ e => by have := f.label.high e;omega⟩)

theorem Slide.move_tall (v : Slide B A a L x) (l : t < x) (h : TallAt B i k q t) :
    TallAt A (push a L i) k (push a L q) (push a L t) := by
  obtain ⟨b,_,_,z,e,c⟩ := h
  exact ⟨_,_,_,(shift_image v (Nat.lt_of_le_of_lt c.le l)).mpr z,
    e.imp_right (fun y => ⟨y.1,push_strict _ _ y.2⟩),(v.path' l).mpr c⟩

theorem Segment.ref (v : Segment A B a L x K r y) (u : i ≤ a) (t' : Touch B i x) :
    Touch A i (x+L) := by
  rcases Nat.eq_or_lt_of_le u with t|t
  · subst i;exact v.stem.trans v.target
  exact ((v.valid.interval t' t (Nat.le_of_lt v.cut)).change v.pre.symm v.cut).trans
    (v.stem.trans v.target)

theorem Segment.live_pre (v : Segment A B a L x K r y) (l : t ≤ a) (f : Live B t) :
    Live A t := by
  rcases Nat.eq_or_lt_of_le l with t'|t'
  · subst t;exact v.stem.live v.original
  exact Touch.change f v.pre.symm (Nat.lt_of_le_of_lt t' v.cut)

theorem Segment.front (v : Segment A B a L x K r y) (h : Mark A d i J s)
    (l : t ≤ a) (b : Touch B i t) : AtDesc B d i J s t := by
  have u := Nat.lt_of_le_of_lt l v.cut
  have z := b.lt
  have e := Nat.lt_trans z u
  have path := b.change v.pre.symm u
  have keep : LastIn A i t → LastIn B i t := by
    intro f y
    rcases Nat.eq_or_lt_of_le l with g|g
    · subst t
      exact f (path.trans (v.stem.live v.original))
    exact f (y.change v.pre.symm (Nat.lt_of_le_of_lt g v.cut))
  refine ⟨fun c g => (h.grows (c.change v.pre.symm u) (v.live_pre l g)).change_prefix v.pre u,?_,?_⟩
  · intro k q f g
    have y' := h.face path ((v.pre u).mp f) (fun b => g ((v.pre u).mpr b))
    exact ⟨keep y'.1,fun ⦃_ _ _⦄ e => y'.2 (e.change v.pre.symm u)⟩
  intro k j c m f
  have old := h.old ((v.pre e).mp c) m path (f.change v.pre.symm u)
  constructor
  · intro n
    obtain ⟨f,_,p⟩ := old.1 (fun t => n (t.change v.pre e))
    exact ⟨keep f,_,p.change v.pre u⟩
  intro g
  obtain ⟨q,_,p⟩ := old.2 (g.change_prefix v.pre.symm u)
  exact ⟨fun y => q (v.live_pre l y),_,p.change v.pre u⟩


theorem Slide.left_ref (v : Slide B A a L x) (s : a < t) (l : t < x)
    (e : i ≤ a) (z : q < a) (g : 0 < L) (f : A k q i (push a L t)) :
    B k q i t := by
  rcases Nat.eq_or_lt_of_le e with rfl|e
  · have h := ((shift_middle v l s (Nat.le_refl _) (Nat.lt_add_of_pos_right g)).mp f).2
    rwa [pull_left _ (Nat.le_of_lt z)] at h
  have h := shift_image (i:=i) (q:=q) (k:=k) v l
  rw [push_left _ z,push_left _ e] at h
  exact h.mp f

theorem Slide.left_bit (v : Slide B A a L x) (l : t < x)
    (e : d < a) (b : B k q d t) : A k q d (push a L t) := by
  have t := (shift_image v l).mpr b
  rwa [push_left _ (Nat.lt_of_le_of_lt (le b) e),push_left _ e] at t

namespace Segment
variable (v' : Segment A B a L x K r y)
include v'
local notation "μ" => push a L

theorem early_path (l : i ≤ a) (u : a < t) (w : t < x) (b : Touch B i t) :
    Touch A i (μ t) := by
  have t' := v'.valid.interval v'.root u (Nat.le_of_lt w)
  have z := (v'.prior.path w).mpr t'
  rw [push_base] at z
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact v'.stem.trans z
  exact ((b.earlier t' l).change v'.pre.symm v'.cut).trans (v'.stem.trans z)

theorem middle (h : Mark A d i J s) (l : i ≤ a) (u : a < t) (w : t < x)
    (b : Touch B i t) (g : Child B i t → TallAt B i J (renew d i s) t) :
    AtDesc B d i J s t := by
  have z := h.parent.path.lt
  have e := Nat.lt_of_lt_of_le z l
  have p := v'.early_path l u w b
  have n : ¬LastIn A i (μ t) := by
    have t' := v'.valid.interval v'.root u (Nat.le_of_lt w)
    have f := (v'.prior.path w).mpr t'
    rw [push_base] at f
    have m : Touch A i (x+L) := by
      rcases Nat.eq_or_lt_of_le l with rfl|l
      · exact v'.stem.trans v'.target
      exact ((b.earlier t' l).change v'.pre.symm v'.cut).trans (v'.stem.trans v'.target)
    exact fun y => y (v'.original.interval m (by have := p.lt;omega)
      (by rw [push_right _ (Nat.le_of_lt u)];omega))
  have g' := Nat.lt_of_le_of_lt l v'.cut
  refine ⟨fun c _ => g c,?_,?_⟩
  · intro k q f m
    exact False.elim (n (h.face p (v'.prior.left_bit w e f)
      (fun t => m (v'.prior.left_ref u w l (Nat.lt_of_le_of_lt (le f) e)
        (by have := v'.stem.lt;omega) t))).1)
  intro k j c t' f
  have m := (v'.prior.edge w).mpr f
  rw [push_left _ e] at m
  have old := h.old ((v'.pre g').mp c) (Nat.le_trans t' (show j ≤ μ j by unfold push;split <;>omega)) p m
  constructor
  · intro f'
    exact False.elim (n (old.1 (fun t => f' (t.change v'.pre g'))).1)
  intro f'
  have t0 := v'.prior.move_tall w f'
  rw [push_left _ e] at t0
  obtain ⟨q,p'⟩ := old.2 t0
  rw [← show push a L d = d from push_left L e] at p'
  exact ⟨fun y => q ((v'.live (Nat.le_of_lt u) w).mpr y),v'.top_at u w p' b⟩
end Segment


theorem Assembly.before_cut {w : Gate A} {plan : Plan w} (h : Assembly plan S F B c)
    (v : Shortest A w.a w.m w.last) (f : Mark A d i J r)
    (l : i ≤ w.a) (u : t < w.x) (p : Touch B i t) : AtDesc B d i J r t := by
  have y := h.segment v
  rcases Nat.lt_or_ge w.a t with g|g
  case inr => exact y.front f g p
  apply y.middle f l g u p
  intro z
  rcases Nat.eq_or_lt_of_le l with eq|e
  · subst i
    have x := w.controller (z.change h.pre.symm u) (Nat.lt_of_lt_of_le u w.stop)
    exact ⟨_,_,_,(h.pre u).mpr x,f.below plan.active,.inl rfl⟩
  exact False.elim (z.last e (y.valid.interval y.root g (Nat.le_of_lt u)))

end OneY.Normalization.Table
