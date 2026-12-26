import ScaleSegment

/-!
Inside a marked gap every available address also admits its lower endpoint. An internal descendant sees its upper endpoint as well.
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
theorem Child.interval_loc (c : Child A d i) (o : Ordered A) (b : A (P.tip d 0) d i)
    (l : i ≤ j) (r : Loc A j K) (s : P.tip d 0 ≤ K) (t : K < P.tip i 0) :
    Loc A j (P.tip d 0) := by
  have w := Table.valid b
  have w' : (P.tip i 0).Valid := ⟨w.1,w.2.1.trans c.path.lt.le,w.2.2⟩
  induction K generalizing j with
  | sky => exact (t.not_ge (Addr.le_sky _)).elim
  | tip k q e ih =>
    have g := Addr.q_lower r.valid s (t.trans (Addr.tip_lt _ _ _))
    have g' : d ≤ q := g
    rcases g'.eq_or_lt with y|y
    · subst q
      have a := r.source (c.path.lt.trans_le l)
      exact (loc b).move a s
    have m : i ≤ q := by
      by_contra! u
      exact c.near o y u (touch (r.source (u.trans_le l))) l
    have v := Addr.peel_zero r.valid w' t m
    have z := r.prefix.resolve_left (fun b' => v.not_ge (b'.ge.trans' (Addr.le_sky _)))
    have h := ih m (Loc.of_bit z) (s.trans (Addr.tip_lt _ _ _).le) v
    rcases r.root.eq_or_lt with e'|e'
    · exact (show q = j from e') ▸ h
    exact h.move (r.source e') s

theorem Child.face_end (c : Child B d i) (p : Peak B x K y)
    (u : Touch B i x) (b : B k d x) (z : ¬B k i x)
    (f : ∀ ⦃t⦄, t < x → Touch B i t → B k d t → LastIn B i t ∨ B k i t)
    (o : Ordered B) : y ≤ d := by
  by_contra! l
  have g := touch p.bit
  have t := c.path.lt
  obtain ⟨w,h⟩ := (p.before l).mp b
  rcases Nat.lt_trichotomy i y with a'|a'|a'
  · rcases f p.left (u.earlier g a') w with e|e
    · exact e (o.interval u (by omega) p.left)
    exact z ((p.before a').mpr ⟨e,h⟩)
  · subst i
    exact z (p.lower_path b ((le b).trans l.le))
  exact c.last l (g.earlier u a')

/-- A genuine open-gap address cannot be a zero-degree letter at the parent. -/
theorem gap_not_zero (v : (P.tip d 0).Valid) (w : k.Valid) (l : P.tip d 0 < k)
    (u : k < P.tip i 0) (q : k.q = d) (g : k.deg = 0) : False := by
  cases k with
  | sky => exact u.not_ge (Addr.le_sky _)
  | tip Q s e =>
    change s = d at q;subst s
    obtain rfl : e = 0 := g
    obtain rfl := Addr.base_of_gap w v l.le u
    exact lt_irrefl _ l

end Table

end OmegaY.Normalization.Scale
