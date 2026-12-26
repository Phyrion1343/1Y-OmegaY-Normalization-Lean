import ScaleChildTags

/-!
Exact projection when the root is strictly earlier and the exceptional lip is unavailable.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {w : Gate A} {plan : Plan w}

namespace Plan
variable (p' : Plan w)
include p'
local notation "μ" => push w.a w.d

theorem active_path : Touch A w.a w.x :=
  (w.clash.old p'.active).change w.start (Nat.lt_succ_of_lt w.current)

theorem map_before (l : p'.K.q < w.a) : p'.K.map (μ) = p'.K :=
  map_left (valid p'.top.bit) (by rw [Addr.size_eq (pos p'.top.bit)];exact l)

theorem far_exact (l : p'.K.q < w.a) (v : ¬p'.Cut)
    (m : p'.y = w.a → p'.K.deg = 0) :
    w.X (p'.K.map (μ)) (μ p'.y) w.last := by
  by_cases g : p'.Low
  · rw [g.1,push_at,p'.map_before l]
    exact Classical.byContradiction fun y => v ⟨g,y⟩
  apply (p'.slice.hit _).resolve_right (fun h => Nat.ne_of_lt l h.1)
  intro e b
  rw [Admissible.lip (fun _ => m e)] at b
  exact g ⟨e,m e,b⟩

theorem exact_shift (l : p'.K.q < w.a) (v : ¬p'.Cut)
    (m : p'.y = w.a → p'.K.deg = 0) :
    Slide p'.F A w.a w.d (w.x+1) := by
  apply (p'.slice.exact_hit (p'.far_exact l v m)).target w.start.symm
  intro j y
  unfold Gate.last push;split <;> omega

theorem exact_peak (l : p'.K.q < w.a) (v : ¬p'.Cut)
    (m : p'.y = w.a → p'.K.deg = 0) :
    Peak w.X w.last p'.K (μ p'.y) := by
  have h := (p'.slice.exact_hit (p'.far_exact l v m)).peak (.push w.cut _) p'.top
  rwa [p'.map_before l,push_right w.cut.le] at h

theorem seam_early (l : p'.K.q < w.a) (v : ¬p'.Cut) (t : p'.Seam)
    (m : p'.y = w.a → p'.K.deg = 0) : p'.Cap := by
  have z := p'.exact_peak l v m
  have r : ¬p'.old.down p'.K (μ p'.y) w.last := by
    obtain ⟨e,g⟩ := z.unique p'.old
    rw [e,g]
    exact fun y => lt_irrefl _ ((p'.old.right_iff (Nat.le_refl _)).mp y).2
  have b := (p'.lower t).1
  have h : p'.Low := by
    by_contra n
    have u : p'.y = w.a → ¬p'.old.down (p'.K.lip w.a) w.a w.anchor := by
      intro y e
      rw [Admissible.lip (fun _ => m y)] at e
      exact n ⟨y,m y,(p'.old.down_same w.axis).mp e⟩
    have e := (b.hit u).resolve_right (fun h => Nat.ne_of_lt l h.1)
    rw [p'.map_before l] at e;exact r e
  have e := p'.far_exact l v m
  rw [h.1,push_at,p'.map_before l] at e
  rw [h.1,push_at] at r
  exact ⟨h,t,e,r⟩

theorem pass_at (v : Shortest A w.a w.m w.last)
    (t : Edge A w.a w.anchor K) : Passed p'.F w.a K w.x := by
  intro r d j l u e b
  refine p'.clean v l ?_ b
  intro y k h
  have t' := t.high ((w.start (Nat.lt_succ_of_lt w.axis)).mpr h)
  exact Table.lower (e y) ((p'.same.loc w.cut).mpr (loc h)) t'
end Plan

theorem Mark.controller_bit (h : Mark A d w.a J) (z : w.Active)
    (b : A (P.tip d 0) d w.a) : A (P.tip w.a 0) w.a w.anchor :=
  lower (h.seam z) (h.zero b) (h.at_renew b)

theorem Plan.top_at_mark (p' : Plan w) (h : Mark A d i J) (l : i ≤ w.a)
    (b : A (P.tip d 0) d i) (r : p'.K = P.tip i 0) (n : ¬p'.Seam) : Top A w.last (P.tip i 0) := by
  have s : p'.K.q = i := by rw [r];rfl
  have p : p'.K.deg = 0 := by rw [r];rfl
  have v : ¬p'.Cut := fun z => z.2 (z.1.rises (s.symm ▸ h)
    (by rw [s,r];exact h.at_renew b)).2
  rcases l.eq_or_lt with e|e
  case inr =>
    rw [← r];exact ⟨_,(p'.exact_peak (s.trans_lt e) v (fun _ => p)).change w.start (Nat.lt_succ_self _)⟩
  subst e
  have u := (w.start (Nat.lt_succ_of_lt w.axis)).mp (h.controller_bit p'.active b)
  rw [← r] at u ⊢
  have q := (p'.slice.immediate p'.old (Classical.byContradiction n)).2
  have g : p'.k = p'.K := by
    rcases q with ⟨z,j|j⟩|⟨_,_,j,_⟩
    · have m := p'.old.bit
      rw [j,z] at m
      have v := le m
      rw [Addr.q_map (pos p'.top.bit),s,push_at] at v
      have y := map_up (pushMono w.a w.d) p'.K
      have g : Loc w.X (push w.a w.d p'.y) p'.K := by
        rcases v.eq_or_lt with g|g
        · rw [← g];exact dest u
        have e := source m (by rw [Addr.q_map (pos p'.top.bit),s,push_at];exact g :
          (p'.K.map (push w.a w.d)).q < push w.a w.d p'.y)
        rw [Addr.q_map (pos p'.top.bit),s,push_at] at e
        exact (dest u).move e y
      have r' := round_start (valid p'.top.bit) (pos p'.top.bit) s p w.offset
      exact (p'.old.lost (Table.lower m g y) (by
        rw [show p'.old.down = p'.D from Classical.byContradiction n]
        exact p'.slice.floor_miss r')).2.symm
    · exact j.1
    exact j.trans (Admissible.lip (fun _ => p))
  rw [← g]
  exact ⟨_,p'.old.change w.start (Nat.lt_succ_self _)⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.top_at_mark
