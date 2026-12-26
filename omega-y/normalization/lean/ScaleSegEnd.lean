import ScaleSegRows

/-!
The projected last column cannot create a forbidden strength inside an old marked gap.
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
theorem old_rows (l : a ≤ d) (w : d < i) (g : i < x)
    (h : Mark A (μ d) (μ i) J) (c : Child B d i) : OldRows B d i := by
  intro P j t k b e p f s m
  have n := g.le
  rcases (v'.inside (l.trans_lt w) n p).eq_or_lt with eq|eq
  case inr => exact v'.old_before l w eq h.old b e p f s m
  subst t
  have end' := v'.stops (l.trans_lt w) n
  have leaf := end'.leaf (.inr p)
  rcases lt_or_ge y j with j'|j'
  · have b' := v'.prior.carry g b
    have t := (v'.end_path (l.trans w.le)).mpr p
    have f' := v'.end_edge j' f
    have y' := h.old (P:=P.map (μ)) b' (push_order.mpr e) t f'
      ((shiftMono a L).monotone s) (shiftMono a L m)
    have r := (shiftMono a L).injective (show k.map (μ) = (P.tip d 0).map (μ) from y'.1)
    subst k
    refine ⟨rfl,?_,?_⟩
    · intro v
      have u := y'.2.1 fun u => v ((v'.prior.edge g).mp u)
      exact ⟨end',v'.top_end f.bit u.2⟩
    intro v
    obtain ⟨b0,k0,v0,w0,z0,y0⟩ := v.direct v'.valid
    rcases w0 with eq|r
    · subst b0;exact (y0.not_ge (f.high z0)).elim
    have v1 : TallAt B j (P.tip d 0) b0 := .here z0 y0
    have v2 := (v'.prior.tall (by omega : a ≤ j) r.lt).mpr v1
    have t' := (v'.end_path (by have := v0.path.lt;omega : a ≤ b0)).mpr r
    exact ⟨leaf,v'.top_end f.bit (y'.2.2 (v2.trans (.inr t'))).2⟩
  have t := (v'.peak.high f.bit).1
  rcases lt_or_ge K (P.tip i 0) with z|z
  · have a' : P.tip d 0 = K :=
      (s.trans t).eq_of_not_lt (fun v => v'.peak_gap l w h.old b p (e.trans j') v z)
    have f' : k = P.tip d 0 := le_antisymm (t.trans_eq a'.symm) s
    exact ⟨f',fun _ => ⟨end',_,a'.symm ▸ v'.peak⟩,fun _ => ⟨leaf,_,a'.symm ▸ v'.peak⟩⟩
  have u := v'.can_use l w h p e (touch f.bit)
    (c.interval_loc v'.valid b e (loc f.bit) s m)
  have j₀ := j'.lt_of_ne (fun r => by
    subst j;exact m.not_ge (z.trans_eq (f.unique v'.peak.edge).symm))
  obtain ⟨z₀,_⟩ := (v'.peak.before j₀).mp f.bit
  obtain ⟨k₀,r⟩ := (touch z₀).edge
  have r₀ : k₀ < P.tip i 0 := lt_of_not_ge (fun v => m.not_ge
    (f.high ((v'.peak.before j₀).mpr ⟨Table.lower r.bit u v,z⟩)))
  have p' := v'.valid.interval p (e.trans_lt j₀) v'.peak.left.le
  have h' := v'.old_before l w v'.peak.left h.old b e p' r (s.trans (r.high z₀)) r₀
  have q := (touch v'.peak.bit).live v'.valid
  refine ⟨le_antisymm ((r.high z₀).trans_eq h'.1) s,?_,?_⟩
  · intro v
    exact False.elim ((h'.2.1 v).1.leaf (.inr p') q)
  intro v
  exact False.elim ((h'.2.2 (v.earlier v'.valid j₀ v'.peak.left.le)).1 q)
end Segment

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Segment.old_rows
