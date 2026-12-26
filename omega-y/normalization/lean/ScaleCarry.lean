import ScaleSample

/-!
Paths and lowered columns in a divided interval.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B S F X D Y T V W Z : Table} {a x m n i j y c r s t b : Nat}
  {K L J M : Addr} {u : Gate A} {p : Plan u}
open OneY.Normalization (push pull push_strict pull_push)

theorem Touch.raise {p : Peak F x K y} (v : Touch p.down i x) : Touch F i x := by
  obtain ⟨M,b⟩ := v
  rcases Nat.lt_or_ge i y with t|t
  · exact (touch ((p.left_iff t).mp b)).trans (touch p.bit)
  exact touch ((p.right_iff t).mp b).1

theorem Slice.move_path {p : Peak F x K y} (h : Slice p T D Y a 1)
    (b : Peak T (x+1) M j) (z : Joint A T D b a K y)
    (l : a < i) (v : Touch F i x) : Touch T (i+1) (x+1) := by
  by_cases e : i = y
  · subst y
    rcases h.hit (fun z' => by omega) with m|⟨_,_,_,m⟩
    · rw [push_right (Nat.le_of_lt l)] at m
      exact touch m
    rw [push_right (Nat.le_of_lt l)] at m
    exact touch m
  have t := (p.survives v e).map (h.lower_move b z).inc
  change Touch _ (push a 1 i) (push a 1 x) at t
  rw [push_right (Nat.le_of_lt l),push_right (Nat.le_of_lt h.cut)] at t
  exact t.raise

namespace Division

theorem carry (d : Division A B a J x) (l : a < i) (u : j ≤ x)
    (v : Touch A i j) : Touch B (i+1) (j+1) := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · subst j
    obtain ⟨Y,T,D,_,_,_,_,p,b,f,_,h,_,z⟩ := d.data
    have t := h.move_path b z l (v.change (take_same _ _) (Nat.lt_succ_self _))
    subst T
    exact t.change (take_same _ _).symm (Nat.lt_succ_self _)
  obtain ⟨M,b⟩ := v
  have z := d.slide.carry e b
  rw [push_right (Nat.le_of_lt l),push_right (by have := lt b;omega : a ≤ j)] at z
  exact touch z

theorem carry_down (d : Division A B a J x) (l : a < j) (u : j ≤ x)
    (p : Peak (A.take (j+1)) j K y) :
    ∃ M i, ∃ b : Peak (B.take (j+1+1)) (j+1) M i, ShiftCover p.down b.down a 1 := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · subst j;exact d.lower p
  let f := push a 1
  have m : Slide (A.take (j+1)) (B.take (j+1+1)) a 1 (j+1) := by
    apply ((d.slide.restrict e).source (take_same _ _)).target (take_same _ _).symm
    intro i z
    unfold push;split <;> omega
  have h := m.peak (Single.push l 1) p
  have eq : f j = j+1 := push_right (Nat.le_of_lt l)
  rw [show push a 1 j = j+1 from eq] at h
  have t := d.move (Nat.le_of_lt l) e
  refine ⟨_,_,h,?_,t.inc.both_down p h eq⟩
  apply (t.first.source (p.down_same.restrict l)).target h.down_same.symm
  intro i w
  unfold push;split <;> omega

end Division

theorem Division.after_down (e : Division A B a J x)
    (l : a < i) (w : i < j) (z : j ≤ x)
    (s : A.take (j+1) = F) (p : Peak F j K y) (t : Touch p.down i j) :
    ∃ M b, ∃ u : Peak (B.take (j+1+1)) (j+1) M b,
      ShiftCover p.down u.down a 1 ∧ Touch u.down (i+1) (j+1) := by
  subst F
  obtain ⟨M,b,u,c⟩ := e.carry_down (Nat.lt_trans l w) z p
  have v := t.map c.inc
  change Touch _ (push a 1 i) (push a 1 j) at v
  rw [push_right (Nat.le_of_lt l),push_right (by omega : a ≤ j)] at v
  exact ⟨_,_,u,c,v⟩

theorem Peak.minus (p : Peak F x K y) (b : F M a x)
    (v : F J a x) (s : M < J) : p.down M a x :=
  p.persist b (fun e => (s.trans_le (p.high v).1).ne e.2)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.carry_down
