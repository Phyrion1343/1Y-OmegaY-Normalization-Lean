import ScalePerColumn

/-!
The active anchor and the priority tests cannot split strictly inside an old marked gap.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Child.not_equal (c : Child A d i) (o : Ordered A) (b : A (P.tip d 0) d i)
    (l : i ≤ j) (r : Loc A j K) (s : P.tip d 0 < K) (t : K < P.tip i 0) :
    ¬Edge A d i (P.tip d 0) := by
  have w := Table.valid b
  have w' : (P.tip i 0).Valid := ⟨w.1,w.2.1.trans c.path.lt.le,w.2.2⟩
  induction K generalizing j with
  | sky => exact (t.not_ge (Addr.le_sky _)).elim
  | tip k q e ih =>
    have g := Addr.q_lower r.valid s.le (t.trans (Addr.tip_lt _ _ _))
    have g' : d ≤ q := g
    rcases g'.eq_or_lt with y|y
    · subst q
      have a := r.source (c.path.lt.trans_le l)
      exact fun z => s.not_ge (z.high (c.height o l a))
    have m : i ≤ q := by
      by_contra! u
      exact c.near o y u (touch (r.source (u.trans_le l))) l
    have v := Addr.peel_zero r.valid w' t m
    have z := r.prefix.resolve_left (fun b' => v.not_ge (b'.ge.trans' (Addr.le_sky _)))
    exact ih m (Loc.of_bit z) (s.trans (Addr.tip_lt _ _ _)) v

theorem Mark.anchor_gap (h : Mark A d i J) (b : A (P.tip d 0) d i) (w : Gate A)
    (a' : w.Active) (v : Contains A i w.a) (s : P.tip d 0 < w.H)
    (u : w.H < P.tip i 0) : False := by
  have f := h.parent.interval_loc w.valid b v.le w.row s.le u
  have n := h.parent.not_equal w.valid b v.le w.row s u
  have t := w.predecessor f s
  obtain ⟨K,e⟩ := (touch t).edge
  have p := (v.trans (.inr (w.pressing a'))).to_touch (v.le.trans_lt w.start_anchor)
  have m := (h.old b v.le p e (e.high t) ((w.anchor_bound e.bit).trans u)).2.1 n
  exact m.1.leaf (.inr p) ((w.final a').live w.valid)

theorem upper_gap (v : K.Valid) (w : (P.tip i 0).Valid) (l : i ≤ a) (s : K < P.tip i 0) :
    K.map (push a n) < P.tip i 0 := by
  have e : Admissible a (P.tip i 0) := fun _ => rfl
  exact (Addr.old_below w v l (by simp) s).trans_eq e.lip

variable {w : Gate A} {p' : Plan w}

theorem Plan.Low.avoids (v : p'.Low) (h : Mark A d i J)
    (b : A (P.tip d 0) d i) (c : Contains A i w.a)
    (s : P.tip d 0 < p'.K) (u : p'.K < P.tip i 0) : False := by
  have t := loc v.link
  have f := h.parent.interval_loc w.valid b c.le t s.le u
  have n := h.parent.not_equal w.valid b c.le t s u
  have l : d < w.a := h.parent.path.lt.trans_le c.le
  have y := c.le.trans_lt w.start_anchor
  have z := v.lower f l s
  obtain ⟨K,e⟩ := (touch z).edge
  have x := c.trans (.inr p'.throughX)
  have r := x.to_touch (y.trans w.axis)
  have m := (h.old b y.le r e (e.high z)
    ((v.high e.bit).trans_lt (upper_gap t.valid (h.zero b).valid c.le u))).2.1 n
  obtain ⟨_,g⟩ := m.2
  exact s.not_ge (g.high v.left_bit).1

theorem Plan.Pick.avoids (p : p'.Pick c L) (h : Mark A d i J) (b : A (P.tip d 0) d i)
    (e : Contains A i c) (s : P.tip d 0 < L) (u : L < P.tip i 0) : False := by
  cases p with
  | low v _ => exact (Extra.low _ v).avoids h b (e.trans (row_path (loc (Extra.low _ v).link))) s u
  | inherited => exact h.anchor_gap b w p'.active (e.trans (row_path w.row)) s u
  | direct =>
    have t := (Addr.lip_le w.a w.H).trans_lt u
    apply h.anchor_gap b w p'.active e _ t
    rcases Addr.lip_cases (a:=w.a) (h:=w.H) with v|⟨Q,k,g,r⟩
    · exact s.trans_eq v
    rw [g]
    exact Addr.lt_tip (valid b) (h.parent.path.lt.trans_le e.le) (s.trans_eq r) _

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.Pick.avoids
