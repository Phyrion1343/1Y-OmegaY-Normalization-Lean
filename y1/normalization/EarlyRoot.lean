import ChildTags

/-! # When the terminal row root is earlier than the anchor -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

variable {w : Gate A} {plan : Plan w}

namespace Plan
variable (p' : Plan w)
include p'
local notation "μ" => push w.a w.d

theorem active_path : Touch A w.a w.x :=
  (w.clash.old p'.active).change w.start (Nat.lt_succ_of_lt w.current)

theorem far_exact (l : p'.r < w.a) (v : ¬p'.Cut) :
    w.X p'.K (μ p'.r) (μ p'.y) w.last := by
  by_cases g : p'.Low
  · rw [g.1,push_base,push_left _ l]
    exact Classical.byContradiction fun y => v ⟨g,y⟩
  exact (p'.slice.hit (fun e z => g ⟨e,z⟩)).resolve_right
    (fun h => Nat.ne_of_lt l h.1)

theorem exact_shift (l : p'.r < w.a) (v : ¬p'.Cut) :
    Slide p'.F A w.a w.d (w.x+1) := by
  apply (p'.slice.exact_hit (p'.far_exact l v)).same w.start.symm
  intro j y
  change push _ _ _ < w.last+1
  unfold Gate.last push;split <;> omega

theorem exact_peak (l : p'.r < w.a) (v : ¬p'.Cut) :
    Peak w.X w.last p'.K p'.r (μ p'.y) := by
  have h := (p'.slice.exact_hit (p'.far_exact l v)).peak
    (Stretch.shift_thin w.cut _) p'.top
  change Peak w.X (μ w.x) p'.K (μ p'.r) (μ p'.y) at h
  rwa [push_left _ l,push_right _ (Nat.le_of_lt w.cut)] at h

theorem seam_early (l : p'.r < w.a) (v : ¬p'.Cut) (t : p'.Seam) : p'.Cap := by
  have z := p'.exact_peak l v
  have m : ¬p'.old.down p'.K p'.r (μ p'.y) w.last := by
    obtain ⟨e,f,g⟩ := z.unique p'.old
    rw [e,f,g]
    exact fun y => ((p'.old.right_iff (Nat.le_refl _)).mp y).2 ⟨rfl,rfl,rfl⟩
  have b := (p'.lower t).1
  have h : p'.Low := by
    by_contra n
    have u : p'.y = w.a → ¬p'.old.down p'.K p'.r w.a w.anchor := by
      intro y e
      exact n ⟨y,(p'.old.down_same w.axis).mp e⟩
    have e := (b.hit u).resolve_right (fun h => Nat.ne_of_lt l h.1)
    rw [push_left _ l] at e;exact m e
  have e := p'.far_exact l v
  rw [h.1,push_base,push_left _ l] at e
  rw [h.1,push_base] at m
  exact ⟨h,t,e,m⟩

theorem top_earlier (l : d < w.a) (b : p'.F k d j w.x)
    (f : Top A w.last k d) : p'.K = k ∧ p'.r = d := by
  obtain ⟨i,g⟩ := f
  have u := p'.top.high b
  by_cases y : p'.Low
  · have z := g.high y.left_bit;omega
  rcases p'.slice.hit (fun e t => y ⟨e,t⟩) with h|⟨_,_,h⟩
  · have z := g.high ((w.start (Nat.lt_succ_self _)).mpr h)
    have : p'.r ≤ μ p'.r := by unfold push;split <;> omega
    omega
  have z := g.high ((w.start (Nat.lt_succ_self _)).mpr h);omega

theorem pass_at (v : Shortest A w.a w.m w.last)
    (t : Edge A w.a w.anchor K w.a) : Passed p'.F w.a K w.a w.x := by
  intro r d j l u e b
  refine p'.clean v l ?_ b
  intro y k q h
  have t' := t.high ((w.start (Nat.lt_succ_of_lt w.axis)).mpr h)
  have z : RowAt p'.F w.a k q :=
    (at_row h).change p'.same w.cut
  exact z.down (e y) t'

end Plan

theorem Mark.controller_bit (h : Mark A d w.a J r) (z : w.Active)
    (b : A k d d w.a) : A k w.a w.a w.anchor :=
  RowAt.down (.inl rfl) (h.seam z) (h.at_renew b)

theorem Plan.top_at_mark (p' : Plan w) (h : Mark A d p'.r J r) (l : p'.r ≤ w.a)
    (b : A p'.K d d p'.r) (n : ¬p'.Seam) : Top A w.last p'.K p'.r := by
  have v : ¬p'.Cut := fun z => z.2 (z.1.rises h b)
  rcases Nat.eq_or_lt_of_le l with l|l
  case inr => exact ⟨_,(p'.exact_peak l v).change w.start (Nat.lt_succ_self _)⟩
  have s : A p'.K p'.r w.a w.anchor := by
    have h' : Mark A d w.a J r := l ▸ h
    have b' : A p'.K d d w.a := l ▸ b
    rw [l];exact h'.controller_bit p'.active b'
  have q := (p'.slice.immediate p'.old (Classical.byContradiction n)).2
  have e : p'.K = p'.k ∧ p'.r = p'.q := by
    rcases q with ⟨e,_,u|⟨_,z|⟨_,n⟩⟩⟩|⟨e,u,_⟩
    · exact ⟨e,u⟩
    · omega
    · exact False.elim (n ((w.start (Nat.lt_succ_of_lt w.axis)).mp s))
    exact ⟨e,u⟩
  rw [e.1,e.2]
  exact ⟨_,p'.old.change w.start (Nat.lt_succ_self _)⟩

end OneY.Normalization.Table
