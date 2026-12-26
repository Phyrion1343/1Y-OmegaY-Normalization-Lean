import ScaleEndStay

/-!
Transfer strictly before the projected column, on both sides of the anchor.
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
theorem Mark.high_before (f : Mark A d i J) (b : A k d i) (n : ¬Edge A d i k) :
    TallAt A d k i :=
  ⟨_,_,f.label.bit,lt_of_not_ge fun y =>
    n ⟨b,fun ⦃_⦄ e => (f.label.high e).trans y⟩,.inl rfl⟩

theorem Slide.move_tall (v : Slide B A a L x) (l : t < x) (h : TallAt B i k t) :
    TallAt A (push a L i) (k.map (push a L)) (push a L t) := by
  obtain ⟨b,_,z,e,c⟩ := h
  exact ⟨_,_,v.carry (Nat.lt_of_le_of_lt c.le l) z,shiftMono _ _ e,(v.path' l).mpr c⟩

theorem Segment.ref (v : Segment A B a L x K y) (u : i ≤ a) (t' : Touch B i x) :
    Touch A i (x+L) := by
  rcases Nat.eq_or_lt_of_le u with t|t
  · subst i;exact v.stem.trans v.target
  exact ((v.valid.interval t' t (Nat.le_of_lt v.cut)).change v.pre.symm v.cut).trans
    (v.stem.trans v.target)

theorem Segment.live_pre (v : Segment A B a L x K y) (l : t ≤ a) (f : Live B t) :
    Live A t := by
  rcases Nat.eq_or_lt_of_le l with t'|t'
  · subst t;exact v.stem.live v.original
  exact BelowCol.change f v.pre.symm (Nat.lt_of_le_of_lt t' v.cut)

theorem Segment.front (v : Segment A B a L x K y) (h : Mark A d i J)
    (l : t ≤ a) (b : Touch B i t) : AtDesc B d i J t := by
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
  refine ⟨fun c g => (h.grows (c.change v.pre.symm u) (v.live_pre l g)).same v.pre u,?_,?_⟩
  · intro k f g
    have y' := h.face path ((v.pre u).mp f) (fun b => g ((v.pre u).mpr b))
    exact ⟨keep y'.1,fun ⦃_ _⦄ e => y'.2 (e.change v.pre.symm u)⟩
  intro P j k c m f r n
  have old := h.old ((v.pre e).mp c) m path (f.change v.pre.symm u) r n
  refine ⟨old.1,?_,?_⟩
  · intro n
    obtain ⟨f,_,p⟩ := old.2.1 (fun t => n (t.change v.pre e))
    exact ⟨keep f,_,p.change v.pre u⟩
  intro g
  obtain ⟨q,_,p⟩ := old.2.2 (g.same v.pre.symm u)
  exact ⟨fun y => q (v.live_pre l y),_,p.change v.pre u⟩

theorem Slide.left_ref (v : Slide B A a L x) (s : a < t) (l : t < x)
    (e : i ≤ a) (z : k.q < a) (g : 0 < L) (f : A k i (push a L t)) :
    B k i t := by
  rcases e.eq_or_lt with rfl|e
  · have h := Group.pushPull i L i
    rw [pull_before le_rfl] at h
    obtain ⟨_,m,u,w⟩ := (v.member l s h).mp f
    have r : k.map (push i L) = k := map_left (valid f) (by rw [Addr.size_eq (pos f)];exact z)
    have y := v.early (s.trans l) z (h:=k)
    rw [push_at] at y
    have a' := Loc.of_bit (y.mp (root (v.middle l s le_rfl (Nat.lt_add_of_pos_right g) f)))
    exact lower u a' ((shiftMono i L).le_iff_le.mp (r.le.trans w))
  exact (v.early l e).mp f

theorem Slide.left_bit (v : Slide B A a L x) (l : t < x)
    (e : d < a) (b : B k d t) : A k d (push a L t) := (v.early l e).mpr b

end Table

end OmegaY.Normalization.Scale
