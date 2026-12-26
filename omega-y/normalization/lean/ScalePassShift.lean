import ScaleCloneRows

/-!
Comparisons inside an independently inserted or excised suffix.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w L : Nat}
  {K J H P h k l : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Over.from_composite (l : r < j) (v : 0 < d) (ax : a < j+d)
    (t : Slide A X a L (j+d+1))
    (z : Span A B (push a L ∘ push r d) (j+1))
    (s : Same B X (j+d+L)) (q : Short B (j+d+L) X (j+d+L) (j+d+L)) :
    Over A r d j := by
  let f := push r d
  let g := push a L
  have e : f j = j+d := push_right l.le
  have w : g (f j) = j+d+L := by rw [e];exact push_right ax.le
  have m : Span A X (g ∘ f) j := by
    apply (z.restrict (Nat.le_succ _)).target s
    intro i b
    exact (z.strict b).trans_eq w
  have o := t.cancel_right m (by
    intro i u
    exact Nat.lt_succ_of_le (((pushMono r d) u).trans_eq e).le)
  obtain ⟨C,h⟩ := move_last o l
  have b : Span C B g (f j) := by
    have u := t.restrict (show f j ≤ j+d+1 by omega)
    apply (u.source (by rw [e];exact h.pre)).target s.symm
    intro i hi
    exact (t.strict hi).trans_eq w
  have a' := h.slide.cancel_point z b (Single.push l d)
    (by rw [show push r d j = j+d from e];exact Single.push ax L)
  rw [show push r d j = j+d from e] at a'
  exact ⟨v,l,C,h.slide,h.pre,(Slide.reflect_lt a' t ax s q).2⟩

theorem Slide.pull_over (s : Slide A X a L (j+d+1)) (l : a ≤ r)
    (h : Over X (r+L) d (j+L)) : Over A r d j := by
  obtain ⟨B,p,m,b⟩ := h.failed
  rw [show j+L+d = j+d+L by omega] at m b
  have rj : r < j := by have := h.start;omega
  refine Over.from_composite rj h.width (by omega) s ?_ m b
  rw [commute l]
  apply Span.join (s.restrict (by omega : j+1 ≤ j+d+1)) p
  intro i t
  unfold push;split <;> omega

theorem Slide.push_over (s : Slide F X a L (j+d+1)) (l : a ≤ r)
    (o : X.Ordered) (f : Filled X a L) (e : Enough X F a L r (r+d)) (h : Over F r d j) :
    Over X (r+L) d (j+L) := by
  have v := h.width
  have h' := h.start
  have z : a < j+d := by omega
  obtain ⟨B,t,w,c⟩ := h.failed
  have cur : Slide F X a L (j+d) := s.restrict (Nat.le_succ _)
  obtain ⟨C,m⟩ := move_last (cur.source w) z
  have lost := Slide.strict_lt m.slide s z m.pre c
  rw [show j+d+L = j+L+d by omega] at lost
  refine ⟨v,Nat.add_lt_add_right h' L,C,?_,?_,lost⟩
  · have a' : Match F r F (r+d) r := by
      intro k i u
      unfold col
      rw [← push_at]
      exact (h.prior.early h' u).symm
    have match' := cur.pair l (show r < r+d by omega) (by omega) f e a'
    have first : Slide X C (r+L) d (r+L+1) := by
      apply (Anchor.basic (A:=X) (d:=d) o (.refl _ _) (by
        rw [show r+L+d = r+d+L by omega]
        exact match')).start.target m.pre.symm
      intro i y
      unfold push;split <;> omega
    apply Slide.peel (cur.restrict (show j+1 ≤ j+d by omega)) _ first l h'.le
    rw [← commute l]
    exact t.join m.slide (by intro i u;unfold push;split <;> omega)
  rw [show j+L+d = j+d+L by omega];exact m.pre

theorem Ins.over (h : Ins A B a L) (o : B.Ordered) (l : a ≤ r) :
    Over B (r+L) d (j+L) ↔ Over A r d j := by
  constructor
  · intro v
    have z := v.bound_end
    rw [h.width] at z
    exact Slide.pull_over (h.slide.restrict (by omega : j+d+1 ≤ A.n)) l v
  intro v
  apply Slide.push_over (h.slide.restrict v.bound_end) l o _ _ v
  · intro k i u b
    exact False.elim (h.free u (lt b) (Nat.le_refl _) b)
  intro _ k b
  rcases Nat.eq_or_lt_of_le (Nat.zero_le L) with e|e
  · have := lt b;omega
  exact False.elim (h.free (Nat.le_refl _) (by omega) (Nat.le_refl _) b)

theorem Ins.passed (h : Ins A B a L) (ord : B.Ordered) (l : a ≤ i) :
    Passed B (i+L) (K.map (push a L)) (t+L) ↔ Passed A i K t := by
  constructor
  · intro v r d j z w e o
    refine v (Nat.add_le_add_right z L) (by omega) ?_ ((h.over ord (Nat.le_trans l z)).mpr o)
    intro f
    have b := h.rel.mpr (e (by omega))
    rwa [push_right l,push_right (by omega : a ≤ r+d),
      show r+d+L = r+L+d by omega] at b
  intro v r d j z w e o
  have g := o.start
  have o' : Over A (r-L) d (j-L) := (h.over ord (by omega : a ≤ r-L)).mp
    (by rw [Nat.sub_add_cancel (by omega : L ≤ r),Nat.sub_add_cancel (by omega : L ≤ j)]
        exact o)
  refine v (by omega) (by omega) ?_ o'
  intro f
  apply h.rel.mp
  rw [push_right l,push_right (by omega : a ≤ r-L+d),show r-L+d+L = r+d by omega]
  exact e (by omega)

end Table

end OmegaY.Normalization.Scale
