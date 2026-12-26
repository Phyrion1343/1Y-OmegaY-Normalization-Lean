import ScaleGapRows

/-!
Transfer of old-root constraints to a projected branch before its last column.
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
namespace Segment
variable (v' : Segment A B a L x K y)
include v'
local notation "μ" => push a L
theorem face_before (l : a ≤ d) (w : d < i) (u : t < x)
    (h : Faces A (μ d) (μ i)) (z : Touch B i t) (b : B k d t) (n : ¬B k i t) :
    LastIn B i t ∧ ∀ ⦃K y⦄, Peak B t K y → y ≤ d := by
  obtain ⟨f,g⟩ := h ((v'.prior.path u).mpr z) ((v'.prior.base u).mpr b)
    (fun e => n ((v'.prior.base u).mp e))
  have := z.lt
  exact ⟨v'.last (by omega) (by omega) (Nat.le_of_lt u) f,
    fun ⦃_ _⦄ e => push_order.mp (g (v'.peak_at (by omega) u e))⟩

theorem faces (l : a ≤ d) (c : Child B d i) (w : i ≤ x)
    (h : Faces A (μ d) (μ i)) : Faces B d i := by
  intro k t f b n
  have z := c.path.lt
  rcases Nat.eq_or_lt_of_le (v'.inside (by omega) w f) with e|e
  · subst t
    refine ⟨v'.stops (by omega) w,?_⟩
    intro k' y' p
    apply c.face_end p f b n _ v'.valid
    intro u j t y
    by_cases g : B k i u
    · exact .inr g
    exact .inl (v'.face_before l z j h t y g).1
  exact v'.face_before l z e h f b n

theorem old_before (l : a ≤ d) (w : d < i) (u : t < x)
    (h : OldRows A (μ d) (μ i)) (b : B (P.tip d 0) d i) (e : i ≤ j) (p : Touch B i t)
    (f : Edge B j t k) (m : P.tip d 0 ≤ k) (n : k < P.tip i 0) :
    k = P.tip d 0 ∧
    (¬Edge B d i (P.tip d 0) → LastIn B i t ∧ Top B t (P.tip d 0)) ∧
    (TallAt B j (P.tip d 0) t → ¬Live B t ∧ Top B t (P.tip d 0)) := by
  have t' := p.lt
  have s := t'.trans u
  have g := h (P:=P.map (μ)) (v'.prior.carry s b) (push_order.mpr e)
    ((v'.prior.path u).mpr p) ((v'.prior.edge u).mpr f)
    ((shiftMono a L).monotone m) (shiftMono a L n)
  refine ⟨(shiftMono _ _).injective g.1,?_,?_⟩
  · intro z
    obtain ⟨l',q⟩ := g.2.1 (fun r => z ((v'.prior.edge s).mp r))
    exact ⟨v'.last (by omega) (by omega) (by omega) l',
      v'.top_at (by omega) u q p⟩
  intro r'
  obtain ⟨l',q⟩ := g.2.2 ((v'.prior.tall (by omega) u).mpr r')
  exact ⟨fun z => l' ((v'.live (by omega) u).mpr z),v'.top_at (by omega) u q p⟩

theorem can_use (l : a ≤ d) (w : d < i) (h : Mark A (μ d) (μ i) J)
    (p : Touch B i x) (u : i ≤ j) (r : Touch B j x) (f : Loc B j (P.tip d 0)) :
    Loc B j (P.tip i 0) := by
  have g := r.lt
  have ti := (show Contains B i x from .inr p).earlier (.inr r) u
  have t := (v'.prior.path' g).mpr ti
  have v := (v'.live (by omega) g).mpr (r.live v'.valid)
  have z := v'.prior.carry g (f.source (w.trans_le u))
  apply (v'.prior.loc_iff g).mp
  rcases u.eq_or_lt with eq|eq
  · subst j;exact h.zero z
  exact Loc.of_bit (h.request v'.original (t.to_touch (push_strict a L eq)) v z)

theorem peak_gap (l : a ≤ d) (w : d < i) (h : OldRows A (μ d) (μ i))
    (b : B (P.tip d 0) d i) (u : Touch B i x) (e : i ≤ y) (f : P.tip d 0 < K)
    (g : K < P.tip i 0) : False := by
  have s := v'.prior.carry u.lt b
  rcases v'.peak_row (l.trans_lt (w.trans_le e)) with z|⟨z,q,_⟩
  · have t := h (P:=P.map (μ)) s (push_order.mpr e) ((v'.end_path (l.trans w.le)).mpr u) z
      ((shiftMono a L).monotone f.le) (shiftMono a L g)
    exact f.ne ((shiftMono _ _).injective t.1).symm
  have v := Table.valid v'.peak.bit
  have j := Addr.q_lower v f.le (g.trans (Addr.tip_lt _ _ _))
  exact gap_not_zero (Table.valid b) v f g (le_antisymm (z.trans_le l) j) q
end Segment

end Table

end OmegaY.Normalization.Scale
