import ScaleSegEnd

/-!
The source rule on the interior of a projection, with no prior bound on its ambient width.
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
theorem nonterminal (l : a < i) (u : i ≤ x) (v : Live B i) : i < x := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · subst i;exact False.elim ((v'.stops l (Nat.le_refl _)) v)
  exact e

theorem grows (l : a < i) (u : i < x)
    (h : Starts A (μ d) (μ i) (J.map (μ))) : Starts B d i J := by
  intro b c f
  have v := Nat.lt_trans l c.path.lt
  have z := v'.nonterminal v (v'.inside l (Nat.le_of_lt u) c.path) f
  have m := h ((v'.branch (Nat.le_of_lt l) (Nat.le_of_lt z)).mpr c)
    ((v'.live (Nat.le_of_lt v) z).mpr f)
  rw [push_renew] at m
  exact (v'.prior.tall (Nat.le_of_lt l) z).mp m

theorem inherit_mark (l : a ≤ d) (u : i < x)
    (h : Mark A (μ d) (μ i) (J.map (μ))) : Mark B d i J := by
  have c := (v'.branch l (Nat.le_of_lt u)).mp h.parent
  have t := c.path.lt
  have b := Nat.lt_of_le_of_lt l t
  have z : Contains B a d :=
    v'.valid.between (.inr v'.root) l (Nat.le_of_lt (Nat.lt_trans t u))
  have e := (v'.prior.edge u).mp h.label
  have g := v'.prior.static (K:=J) l (t.trans u) v'.original (v'.pre.symm.restrict v'.cut)
    z (Table.valid e.bit) (pos e.bit)
  refine ⟨c,?_,e,g.mp h.quiet,?_,v'.grows b u h.grows,
    v'.faces l c u.le h.face,v'.old_rows l t u h c,?_⟩
  · intro k j l'
    exact (v'.prior.base (t.trans u)).symm.trans ((h.same (push_strict _ _ l')).trans
      (v'.prior.base u))
  · intro r
    exact Addr.deg_map.symm.trans (h.proper (by rw [Addr.q_map (pos e.bit),r]))
  intro k j _ q _
  exact (v'.clear b).restrict (v'.inside b (Nat.le_of_lt u) q.1.path)

theorem inner_tag {o p' : Nat → Nat} (v : Tagged A o n) (l : a < i) (u : i ≤ x)
    (f : ∀ j, a < j → j ≤ x → p' j = o (μ j)) (z : p' a = o a)
    (b : Live B i) : TaggedAt B p' n i := by
  have e := v'.nonterminal l u b
  have g := v ((v'.live (Nat.le_of_lt l) e).mpr b)
  refine ⟨by rw [f i l u];exact g.bound,?_⟩
  intro d c
  have y := c.path.lt
  have t : a ≤ d := Nat.le_of_not_lt fun t =>
    c.last t (v'.valid.interval v'.root l u)
  have h := g.above ((v'.branch t u).mpr c)
  have w : p' d ≤ o (μ d) := by
    rcases Nat.eq_or_lt_of_le t with t|t
    · subst d;rw [z,push_at]
      exact v.along v'.original (.inr v'.stem) (v'.target.live v'.original)
    exact Nat.le_of_eq (f d t (by omega))
  rw [f i l u]
  refine ⟨Nat.le_trans w h.1,?_⟩
  intro m
  obtain ⟨J,q⟩ := h.2 (by have := h.1;omega)
  obtain ⟨M,k,p⟩ := v'.prior.at_image e q.label.bit
  have eq := le_antisymm p (q.label.high (v'.prior.carry e k))
  exact ⟨M,v'.inherit_mark t e (by rwa [← eq])⟩
end Segment

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Segment.inherit_mark
#print axioms OmegaY.Normalization.Scale.Table.Segment.inner_tag
