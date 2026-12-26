import ScaleBackMark

/-!
Inserting an independent portion before the marked child.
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

theorem Ins.forward_pass (h : Ins A B a f) (l : a ≤ i) (u : i ≤ t) (v : Passed A i K t) :
    Passed B (push a f i) (K.map (push a f)) (push a f t) := by
  rw [push_right l,push_right (l.trans u)]
  intro r d j z w e o
  have g := o.start
  have t' := o.bound_end
  rw [h.width] at t'
  have o' : Over A (r-f) d (j-f) :=
    Slide.pull_over (h.slide.restrict (by omega : j-f+d+1 ≤ A.n)) (by omega : a ≤ r-f)
    (by rw [Nat.sub_add_cancel (by omega : f ≤ r),Nat.sub_add_cancel (by omega : f ≤ j)]
        exact o)
  refine v (by omega) (by omega) ?_ o'
  intro eq
  apply h.rel.mp
  rw [push_right l,push_right (by omega : a ≤ r-f+d),show r-f+d+f = r+d by omega]
  exact e (by omega)


namespace Ins
variable (h : Ins A B m n)
include h
local notation "μ" => push m n
theorem mark_forward (l : m ≤ i) (z : Mark A d i J) : Mark B (μ d) (μ i) (J.map (μ)) := by
  have p := Table.pos z.label.bit
  refine ⟨h.child.mpr z.parent,h.match_iff.mpr z.same,h.edge.mpr z.label,
    (h.static p).mpr z.quiet,?_,?_,?_,?_,?_⟩
  · intro e
    rw [Addr.q_map p] at e
    exact Addr.deg_map.trans (z.proper ((pushMono _ _).injective e))
  · intro b c v
    obtain ⟨b,rfl⟩ := push_onto n l c.path.lt.le
    have c' := h.child.mp c
    rw [push_renew]
    exact h.tall_at.mpr (z.grows c' ((h.live_at (l.trans c'.path.lt.le)).mp v))
  · intro k t w b g
    obtain ⟨t,rfl⟩ := push_onto n l w.lt.le
    obtain ⟨k,rfl,b'⟩ := h.project_bit b
    have t' := h.paths.mp w
    have u := z.face t' b' (fun e => g (h.rel.mpr e))
    refine ⟨(h.stops (l.trans t'.lt.le)).mpr u.1,?_⟩
    intro K y e
    obtain ⟨K,y,rfl,rfl,_⟩ := h.old e.bit
    exact push_order.mpr (u.2 (h.peaks.mp e))
  · intro P j t k b v w e a₁ a₂
    obtain ⟨Q,rfl⟩ := h.old_tip b
    obtain ⟨j,rfl⟩ := push_onto n l v
    obtain ⟨t,rfl⟩ := push_onto n l w.lt.le
    obtain ⟨k,rfl,_⟩ := h.project_bit e.bit
    have q := z.old (P:=Q) (h.rel.mp b) (push_order.mp v) (h.paths.mp w)
      (h.edge.mp e) ((shiftMono m n).le_iff_le.mp a₁) ((shiftMono m n).lt_iff_lt.mp a₂)
    have mt := l.trans (h.paths.mp w).lt.le
    refine ⟨congrArg (Addr.map (μ)) q.1,?_,?_⟩
    · intro u
      obtain ⟨a,o⟩ := q.2.1 (fun v => u (h.edge.mpr v))
      exact ⟨(h.stops mt).mpr a,h.tops.mpr o⟩
    intro f
    obtain ⟨a,o⟩ := q.2.2 (h.tall_at.mp f)
    exact ⟨fun v => a ((h.live_at mt).mp v),h.tops.mpr o⟩
  intro P t b v w
  obtain ⟨Q,rfl⟩ := h.old_tip b
  obtain ⟨t,rfl⟩ := push_onto n l v.1.path.lt.le
  have t' := (push_less.mp v.1.path.lt).le
  exact h.forward_pass l t'
    (z.shield (P:=Q) (h.rel.mp b) ((h.end_at (l.trans t')).mp v) (h.tops.mp w))
end Ins

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Ins.mark_back
#print axioms OmegaY.Normalization.Scale.Table.Ins.mark_forward
