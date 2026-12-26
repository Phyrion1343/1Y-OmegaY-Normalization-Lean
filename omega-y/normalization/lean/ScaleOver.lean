import ScaleCompare

/-!
A failing return, pulled through another stretch of the matched segment.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
theorem Slide.reflect_lt (p : A.Slide X a d (x+1)) (q : B.Slide Y a d (x+1))
    (l : a < x) (e : Same X Y (x+d)) (t : Short X (x+d) Y (x+d) (x+d)) :
    Same A B x ∧ Short A x B x x := by
  rw [← push_right l.le] at t e
  exact p.short_of q e (Single.push l d) t

theorem Slide.strict_lt (p : A.Slide X a d (x+1)) (q : B.Slide Y a d (x+1))
    (l : a < x) (e : Same X Y (x+d)) (t : Short A x B x x) :
    Short X (x+d) Y (x+d) (x+d) := by
  rw [← push_right l.le] at e ⊢
  exact p.short_map q e (Single.push l d) t

structure Moved (A B C : Table) (a d x : ℕ) : Prop where
  pre : Same C B (x+d)
  slide : A.Slide C a d (x+1)
  width : C.n = x+d+1
  ordered : A.Ordered → B.Ordered → C.Ordered

theorem move_last (p : A.Slide B a d x) (l : a < x) :
    ∃ C, Moved A B C a d x := by
  have y := p.add_same
  have w := p.add_n
  rw [push_right l.le] at y w
  exact ⟨_,y,p.add_span (Span.push_range l),w,fun o v => p.add_order o v (Span.push_range l)⟩

structure Over (A : Table) (r d j : ℕ) : Prop where
  width : 0 < d
  start : r < j
  failed : ∃ B, Slide A B r d (j+1) ∧ Same B A (j+d) ∧ Short B (j+d) A (j+d) (j+d)

namespace Over

theorem bound_end (h : Over A r d j) : j+d < A.n := by
  obtain ⟨_,_,_,z⟩ := h.failed
  obtain ⟨_,_,_,b,_⟩ := z.witness
  exact bound b

theorem prior (h : Over A r d j) : Slide A A r d j := by
  obtain ⟨_,s,w,_⟩ := h.failed
  apply (s.restrict (Nat.le_succ _)).target w
  intro i l
  exact (s.strict l).trans_eq (push_right h.start.le)

theorem change (h : Over A r d j) (s : Same X A (j+d+1)) : Over X r d j := by
  obtain ⟨B,t,u,e⟩ := h.failed
  refine ⟨h.width,h.start,B,t.source (s.restrict (by omega)),
    u.trans (s.symm.restrict (Nat.le_succ _)),?_⟩
  exact e.trans_dom (s.symm.match_col (Nat.lt_succ_self _) _).dom

theorem pull (l : r < j) (v : 0 < d) (ax : a < j+d)
    (t : Slide A A a L (j+d+1))
    (z : Span A B (push a L ∘ push r d) (j+1))
    (s : Same B A (j+d+L)) (q : Short B (j+d+L) A (j+d+L) (j+d+L)) :
    Over A r d j := by
  let f := push r d
  let g := push a L
  have e : f j = j+d := push_right l.le
  have w : g (f j) = j+d+L := by rw [e];exact push_right ax.le
  have m : Span A A (g ∘ f) j := by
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

end Over

end Table

end OmegaY.Normalization.Scale
