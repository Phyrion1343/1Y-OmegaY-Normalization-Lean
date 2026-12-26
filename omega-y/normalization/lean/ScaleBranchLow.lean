import ScaleSeamRows

/-!
Direct children at the final anchor and the lower bounds of a low return.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {w : Gate A}

theorem AtMost.child (v : AtMost X Y t) (c : Child Y i t)
    (l : i ≤ j) (b : X k j t) : Y k j t := by
  by_contra z
  obtain ⟨_,_,y,_,h,_⟩ := v (lt b) b z
  exact c.last (Nat.lt_of_le_of_lt l y) (touch h)

/-- Even in the first unequal column, the strength of the direct
child above the anchor covers the incoming link. -/
theorem Plan.from_anchor (p : Plan w) (c : Child A w.anchor b) (z : b ≤ w.last)
    (v : A K w.a w.anchor) : A (K.map (push w.a w.d)) w.anchor b := by
  have L := c.path.lt
  have match' : ∀ {k j}, w.anchor ≤ j → w.Z k j b → A k j b := by
    intro k j l h
    apply (w.start (Nat.lt_succ_of_le z)).mpr
    rcases Nat.eq_or_lt_of_le z with e|e
    · subst b
      exact AtMost.child w.clash.lost.1
        (c.change w.start.symm (Nat.lt_succ_self _)) l h
    exact (w.clash.prior e).mp h
  have y : w.a < b-w.d := by unfold Gate.anchor at L;omega
  have u : b-w.d ≤ w.x := by unfold Gate.last at z;omega
  have g : push w.a w.d (b-w.d) = b := by rw [push_right (Nat.le_of_lt y)];omega
  have lift : ∀ {k j}, w.a ≤ j → w.X k j (b-w.d) →
      A (k.map (push w.a w.d)) (j+w.d) b := by
    intro k j l h
    have v' := w.clash.repeated.carry (Nat.lt_succ_of_le u) h
    rw [g,push_right l] at v'
    exact match' (Nat.add_le_add_right l _) v'
  have c' : Child w.X w.a (b-w.d) := by
    constructor
    · exact w.clash.ordered.interval (w.clash.old p.active) y u
    intro j l e
    obtain ⟨_,f⟩ := e
    exact c.last (Nat.add_lt_add_right l _) (touch (lift (Nat.le_of_lt l) f))
  have t' := c'.height w.clash.ordered (Nat.le_trans u (Nat.le_trans w.stop w.border))
    ((w.start (Nat.lt_succ_of_lt w.axis)).mp v)
  exact lift (Nat.le_refl _) t'

theorem map_before (v : K.Valid) (b : K.q ≤ a) (e : K ≠ .sky) :
    K ≤ K.map (push a d) := by
  cases K with
  | sky => contradiction
  | tip P q g =>
    have x : q ≤ a := b
    rw [Addr.map_tip,map_left v.1 (v.2.1.trans x)]
    rcases x.eq_or_lt with rfl|l
    · rw [push_at]
      rcases Nat.eq_zero_or_pos d with rfl|c
      · exact le_rfl
      exact (Addr.tip_left P (Nat.lt_add_of_pos_right c) g g).le
    rw [push_left l]

theorem Slice.low_bit {p : Peak F x K y} (h : Slice p X Z Y a d)
    (g : y = a) (z : K.deg = 0) (b : X K a (a+d)) : X K a (x+d) := by
  subst y
  rcases h.classify with (v|⟨_,_,_,v⟩)|⟨_,_,t,_⟩
  · rw [push_at] at v
    exact Table.trans b v (map_before (valid b) (le b) (Table.pos b))
  · rw [push_at] at v
    exact Table.trans b v
  have w : Admissible a K := fun _ => z
  rwa [w.lip] at t

theorem Plan.Low.left_bit {p : Plan w} (l : p.Low) : A p.K w.a w.last :=
  (w.start (Nat.lt_succ_self _)).mpr (p.slice.low_bit l.1 l.2.1 l.2.2)

theorem Plan.Low.link {p : Plan w} (l : p.Low) : A p.K w.a w.anchor :=
  (w.start (Nat.lt_succ_of_lt w.axis)).mpr l.2.2

theorem Plan.Low.lower {p : Plan w} (l : p.Low) (b : Loc A w.a K)
    (r : K.q < w.a) (v : K < p.K) : A K w.anchor w.last := by
  have b' : Loc p.F p.y K := by rw [l.1];exact (p.prev.loc w.cut).mpr b
  have e := p.slice.image le_rfl (p.top.edge_iff.mpr ⟨b',v⟩)
  rw [l.1,push_at,map_left b.valid ((Addr.size_eq b.pos).trans_le r)] at e
  exact (w.start (Nat.lt_succ_self _)).mpr e

theorem Plan.Low.high {p : Plan w} (l : p.Low) (b : A K w.anchor w.last) :
    K ≤ p.K.map (push w.a w.d) := by
  have t := (w.start (Nat.lt_succ_self _)).mp b
  have v := p.slice.upper (by rw [l.1,push_at]) t
  rw [← p.slice.fx] at v
  exact ((p.slice.ceil.peak (.push w.cut _) p.top).high v).1

end Table

end OmegaY.Normalization.Scale
