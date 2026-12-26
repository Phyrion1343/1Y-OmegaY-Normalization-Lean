import ScaleIndependent

/-!
Marks surviving excision of an independent segment.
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

namespace Ins
variable (h : Ins A B m n)
include h
local notation "μ" => push m n
theorem shrunk (w : Ordered B) (u : Live A i) : Live B (μ i) :=
  (h.paths.mpr u).live w

theorem last_back (w : Ordered B) (l : i ≤ j)
    (z : LastIn B (μ i) (μ j)) : LastIn A i j :=
  fun b => z (w.interval (h.paths.mpr b) (Nat.lt_succ_of_le (push_order.mpr l))
    (push_strict _ _ (Nat.lt_succ_self _)))

theorem pass (w : Ordered B) (l : m ≤ i) (z : i ≤ t) :
    Passed B (μ i) (K.map (μ)) (μ t) ↔ Passed A i K t := by
  rw [push_right l,push_right (l.trans z)]
  exact h.passed w l

theorem mark_cut (o : Ordered B) (z : Mark B (μ d) (μ i) (J.map (μ)))
    (s : Shields A d i) : Mark A d i J := by
  have p := Table.pos (h.rel.mp z.label.bit)
  refine ⟨h.child.mp z.parent,h.match_iff.mp z.same,h.edge.mp z.label,
    (h.static p).mp z.quiet,?_,?_,?_,?_,s⟩
  · intro e
    exact Addr.deg_map.symm.trans (z.proper (by rw [Addr.q_map p,e]))
  · intro b c v
    have u := z.grows (h.child.mpr c) (h.shrunk o v)
    rw [push_renew] at u
    exact h.tall_at.mp u
  · intro k t w b g
    have u := z.face (h.paths.mpr w) (h.rel.mpr b) (fun e => g (h.rel.mp e))
    exact ⟨h.last_back o w.lt.le u.1,fun ⦃_ _⦄ e => push_order.mp (u.2 (h.peaks.mpr e))⟩
  intro P j t k b v w e a₁ a₂
  have q := z.old (P:=P.map (μ)) (h.rel.mpr b) (push_order.mpr v) (h.paths.mpr w)
    (h.edge.mpr e) ((shiftMono m n).monotone a₁) (shiftMono m n a₂)
  refine ⟨(shiftMono m n).injective q.1,?_,?_⟩
  · intro u
    obtain ⟨a,y⟩ := q.2.1 (fun v => u (h.edge.mp v))
    exact ⟨h.last_back o w.lt.le a,h.tops.mp y⟩
  intro f
  obtain ⟨a,y⟩ := q.2.2 (h.tall_at.mpr f)
  exact ⟨fun v => a (h.shrunk o v),h.tops.mp y⟩

theorem mark_back (o : Ordered B) (l : m ≤ i)
    (z : Mark B (μ d) (μ i) (J.map (μ))) : Mark A d i J := by
  apply h.mark_cut o z
  intro P t b v w
  have t' := v.1.path.lt.le
  exact (h.pass o l t').mp (z.shield (P:=P.map (μ))
    (h.rel.mpr b) ((h.end_at (l.trans t')).mpr v) (h.tops.mpr w))

theorem old_tip (v : B (P.tip (μ d) 0) (μ d) (μ i)) :
    ∃ Q, P = Addr.map (μ) Q := by
  obtain ⟨K,e,_⟩ := h.project_bit v
  cases K with
  | sky => contradiction
  | tip Q r k => exact ⟨_,(Addr.tip.inj e).1⟩
end Ins

end Table

end OmegaY.Normalization.Scale
