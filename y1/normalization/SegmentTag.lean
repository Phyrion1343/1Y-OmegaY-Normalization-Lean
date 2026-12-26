import SegRows

/-! # Passing all origin conditions to the interior of a projection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace Segment
variable (v' : Segment A B a L x K r y)
include v'
local notation "μ" => push a L

theorem nonterminal (l : a < i) (u : i ≤ x) (v : Live B i) : i < x := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · subst i;exact False.elim ((v'.stops l (Nat.le_refl _)) v)
  exact e

theorem grows (l : a < i) (u : i < x)
    (h : Starts A (μ d) (μ i) J (μ s)) : Starts B d i J s := by
  intro b c f
  have v := Nat.lt_trans l c.path.lt
  have z := v'.nonterminal v (v'.inside l (Nat.le_of_lt u) c.path) f
  have m := h ((v'.branch (Nat.le_of_lt l) (Nat.le_of_lt z)).mpr c)
    ((v'.live (Nat.le_of_lt v) z).mpr f)
  rw [push_renew] at m
  exact (v'.prior.tall (Nat.le_of_lt l) z).mp m

theorem inherit_mark (l : a ≤ d) (u : i < x)
    (h : Mark A (μ d) (μ i) J (μ s)) : Mark B d i J s := by
  have c := (v'.branch l (Nat.le_of_lt u)).mp h.parent
  have t := c.path.lt
  have b := Nat.lt_of_le_of_lt l t
  have z : Contains B a d :=
    v'.valid.between (.inr v'.root) l (Nat.le_of_lt (Nat.lt_trans t u))
  have g := v'.prior.static (K:=J) (r:=s) l (Nat.lt_trans t u) v'.original (v'.pre.symm.restrict v'.cut) z
  refine ⟨c,(v'.prior.edge u).mp h.label,g.mp h.quiet,v'.grows b u h.grows,
    v'.faces l c (Nat.le_of_lt u) h.face,v'.old_rows l t u h c,?_⟩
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
    · subst d;rw [z,push_base]
      exact v.along v'.original (.inr v'.stem) (v'.target.live v'.original)
    exact Nat.le_of_eq (f d t (by omega))
  rw [f i l u]
  refine ⟨Nat.le_trans w h.1,?_⟩
  intro m
  obtain ⟨J,s,q⟩ := h.2 (by have := h.1;omega)
  have w' := v'.prior.at_image e q.label.bit
  have eq := q.label.high ((shift_image v'.prior e).mpr w')
  have s' : μ (pull a L s) = s :=
    Nat.le_antisymm (by omega) ((Stretch.shift a L).infl s)
  exact ⟨J,pull a L s,v'.inherit_mark t e (by rw [s'];exact q)⟩
end Segment

end OneY.Normalization.Table
