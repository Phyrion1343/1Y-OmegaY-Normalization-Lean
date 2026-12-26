import ScaleRewrite

/-!
Lifting a return through a second insertion. The equality at the left anchor requires coverage of the gap.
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
def Enough (X F : Table) (a L r i : Nat) :=
  r = a → ∀ ⦃k⦄, X k a (a+L) → F k a i

theorem Slide.pair (s : Slide F X a L n) (l : a ≤ r) (z : r < j) (y : j < n)
    (f : Filled X a L) (e : Enough X F a L r j) (u : Match F r F j r) :
    Match X (r+L) X (j+L) (r+L) := by
  rw [← push_right l, ← push_right (l.trans z.le)]
  intro k i hi
  unfold col
  have v := Group.pushPull a L i
  have w := pull_le_iff.mpr hi.le
  rcases Nat.eq_or_lt_of_le w with h|h
  · rw [h] at v
    obtain ⟨rfl,ia,ij⟩ := v.push_cases.resolve_left hi.ne
    rw [s.member y z v,push_at]
    constructor
    · intro b
      obtain ⟨k,c,t⟩ := f ia b
      exact ⟨.inr b,k,e rfl c,t⟩
    rintro ⟨v,_⟩
    exact v.resolve_left fun e => ij.ne e.1
  rw [s.member (z.trans y) h v,s.member y (h.trans z) v]
  refine and_congr_right fun _ => exists_congr fun b => ?_
  exact and_congr_left fun _ => u h

theorem Slide.peel (v : Slide A B a L (j+1))
    (p : Span A C (push (r+L) d ∘ push a L) (j+1))
    (b : Slide B C (r+L) d (r+L+1)) (l : a ≤ r) (w : r ≤ j) :
    Slide B C (r+L) d (j+L+1) := by
  suffices ∀ k, r ≤ k → k ≤ j → Slide B C (r+L) d (k+L+1) from this j w le_rfl
  intro k y z
  induction k, y using Nat.le_induction with
  | base => exact b
  | succ k g ih =>
    have q : a < k+1 := by omega
    have old := ih (by omega)
    have eq : push a L (k+1) = k+L+1 := (push_right q.le).trans (by omega)
    rw [← eq] at old
    have t := (v.restrict (Nat.succ_le_succ z)).cancel_point
      (p.restrict (Nat.succ_le_succ z)) old (Single.push q L)
      (Single.push (by rw [eq];omega) d)
    rwa [eq,show k+L+1 = k+1+L by omega] at t

theorem Slice.lift_over {p : Peak F x K y} (s : Slice p X Z Y a L)
    (o : Ordered F) (h : Over F r d j) (last : j+d = x) (l : a ≤ r)
    (e : Enough X F a L r (r+d)) : Over X (r+L) d (j+L) := by
  subst x
  have v := h.width
  have h' := h.start
  have z := s.cut
  have prior := s.ceil.restrict (Nat.le_succ _)
  have cur : Slide F X a L (j+d) := prior.target s.end'.symm (fun _ u =>
    (prior.strict u).trans_eq (push_right z.le))
  obtain ⟨B,b,t,w,c⟩ := h.ordered_witness o
  obtain ⟨C,m⟩ := move_last (cur.source w) z
  have lost : Short C (j+d+L) X (j+d+L) (j+d+L) := by
    have low := p.no_between w b c
    have pre := w.trans p.down_same.symm
    rcases pre.tri with u|u|u
    · exact (m.slide.strict_lt s.floor z (m.pre.trans s.start.symm) u).trans s.above
    · have y' := slide_same (m.slide.source (pre.column u).symm) s.floor z.le
        ((m.pre.trans s.start.symm).restrict (by omega))
      exact y'.symm.short s.above
    exact False.elim (u.not_ge low)
  rw [show j+d+L = j+L+d by omega] at lost
  refine ⟨v,Nat.add_lt_add_right h' L,C,?_,?_,lost⟩
  · have a' : Match F r F (r+d) r := by
      intro k i u
      unfold col
      rw [← push_at]
      exact (h.prior.early h' u).symm
    have match' := cur.pair l (show r < r+d by omega) (by omega) s.filled e a'
    have first : Slide X C (r+L) d (r+L+1) := by
      refine (Anchor.basic (m.ordered b s.ordered) (m.pre.symm.restrict (by omega)) ?_).start
      intro k i u
      unfold col
      rw [show r+L+d = r+d+L by omega,m.pre (show r+d+L < j+d+L by omega)]
      exact match' u
    apply Slide.peel (cur.restrict (show j+1 ≤ j+d by omega)) _ first l h'.le
    rw [← commute l]
    exact t.join m.slide (by intro i u;unfold push;split <;> omega)
  rw [show j+L+d = j+d+L by omega];exact m.pre

theorem Plan.clean {gate : Gate A} (p : Plan gate)
    (u : Shortest A gate.a gate.m gate.last)
    (l : gate.a ≤ r) (e : Enough gate.X p.F gate.a gate.d r (r+d)) :
    ¬Over p.F r d j := by
  intro h
  have y := h.bound_end
  rw [p.slice.left] at y
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with z|z
  · have w := p.slice.lift_over p.ordered h z l e
    have eq : j+gate.d+d = gate.last := by unfold Gate.last;omega
    have v := w.change (by rw [eq];exact gate.start : Same A gate.X (j+gate.d+d+1))
    have b := u.least (show Excess A (r+gate.d) (r+gate.d+d) gate.last from
      ⟨d,j+gate.d,rfl,eq,v⟩)
    have := h.start
    have := gate.stop
    omega
  have v := h.change (p.prev.symm.restrict z)
  exact u.prior.block (by unfold Gate.last;omega) v

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.clean
