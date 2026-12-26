import ScaleShortest

/-!
The shortest controller is reachable locally, and its periodic stream has the required overshoot.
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
theorem Over.ordered_witness (v : Over A r d j) (o : Ordered A) :
    ∃ B, Ordered B ∧ Slide A B r d (j+1) ∧ Same B A (j+d) ∧ Short B (j+d) A (j+d) (j+d) := by
  obtain ⟨B,s,h,b⟩ := v.failed
  have w := v.start
  obtain ⟨Z,y⟩ := move_last v.prior w
  have u := slide_same y.slide s w.le ((y.pre.trans h.symm).restrict (by omega))
  exact ⟨Z,y.ordered o o,
    y.slide,y.pre,u.symm.short b⟩

/-- When a comparison fails at a raised last digit but has not failed
on the original prefix, it must have matched its original digit. -/
theorem Rise.equality (h : Rise A G (j+d) P a) (v : Over G r d j)
    (u : ¬ Over A r d j) : Slide A A r d (j+1) := by
  have d' := v.width
  have z := v.start
  obtain ⟨B,o,s,w,c⟩ := v.ordered_witness h.ordered
  have l := w.trans h.pre
  have t := s.source (h.pre.symm.restrict (by omega : j+1 ≤ j+d))
  have down := h.peak.no_between w o c
  by_cases m : Match B (j+d) h.peak.down (j+d) (j+d)
  · have p := (w.trans h.peak.down_same.symm).column m
    apply t.target (p.trans h.same)
    intro i b
    unfold push;split <;> omega
  exact False.elim (u ⟨d',z,B,t,l,Short.change_right (show Short B _ _ _ _ from ⟨down,m⟩) h.same.symm⟩)

theorem Shortest.reach (h : Shortest A a m t) (z : Rise A G m P a)
    (l : a < x) (v : x ≤ m) {i b} (u : Rise A F x i b) : Comes G F := by
  have last := h.bad.start
  have bound := h.bad.bound_end
  rcases Nat.eq_or_lt_of_le v with e|e
  · subst x;exact .inl (z.unique u)
  have w' := z.width
  have u' := u.change (z.pre.restrict e) (by omega)
  apply Classical.byContradiction
  intro c
  obtain ⟨n,r,y,f,⟨d,j,rfl,rfl,v'⟩,H,L,n'⟩ := u'.failure z.ordered c
  have first := v'.start
  have d' := v'.width
  have w := v'.bound_end
  have eq : j+d = m := by
    rcases Nat.eq_or_lt_of_le (show j+d ≤ m by omega) with eq|eq
    · exact eq
    exact False.elim (h.prior.block (by omega : j+d < t)
      (v'.change (z.pre.symm.restrict eq)))
  subst m
  have slides := z.equality v' (h.prior.block last)
  have n'' := n'.change (z.pre.symm.restrict (by omega : r+d+1 ≤ j+d)) (by omega)
  have ar : a ≤ r := by
    apply Nat.le_of_not_lt
    intro ra
    apply n''.peak.no_cross n''.ordered n''.same.symm ra (by omega)
    intro i n p w'' g'
    exact slides.across p (Nat.lt_trans w'' (by omega : a < r+d))
      (Nat.le_of_lt first) (Nat.le_refl _) ((z.anchor w'').mp g')
  have g' := h.no_factor ar d' (by omega)
    (by rw [Nat.add_sub_cancel];exact slides)
  omega

theorem Slide.period_same (v : Slide A A a d j) (w : Slide B B a d j)
    (p : Same A B (a+d+1)) (l : a < j) (z : 0 < d) : Same A B (j+d) := by
  induction l with
  | refl => rwa [show a+1+d = a+d+1 by omega]
  | @step j h ih =>
    have u := ih (v.restrict (Nat.le_succ _)) (w.restrict (Nat.le_succ _))
    rw [show j+1+d = j+d+1 by omega]
    exact slide_same (v.source (u.symm.restrict (by omega))) w (Nat.le_of_lt h) p

theorem Excess.stream (h : Excess A a m t) (l : Slide Z Z a (m-a) (t-(m-a)+1))
    (s : Same Z A (m+1)) :
    Same Z A t ∧ Short Z t A t t := by
  obtain ⟨d,j,rfl,rfl,h⟩ := h
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel] at l
  have z := h.width
  have prior := Slide.period_same (l.restrict (Nat.le_succ _)) h.prior s h.start z
  obtain ⟨B,v,w,b⟩ := h.failed
  have pre := s.trans (w.symm.restrict (Nat.add_lt_add_right h.start _))
  have sm := slide_same (l.source (prior.symm.restrict (by omega))) v h.start.le pre
  exact ⟨prior,sm.symm.short b⟩

theorem offset_exists (l : a < m) (w : m < t) :
    ∃ x n, a < x ∧ x ≤ m ∧ x+(n+1)*(m-a) = t := by
  let d := m-a
  have v : 0 < d := Nat.sub_pos_of_lt l
  have eq := Nat.mod_add_div (t-(m+1)) d
  have b := Nat.mod_lt (t-(m+1)) v
  refine ⟨a+1+(t-(m+1))%d,(t-(m+1))/d,by omega,by unfold d at *;omega,?_⟩
  rw [Nat.succ_mul,Nat.mul_comm ((t-(m+1))/d)]
  unfold d at *
  omega

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Shortest.reach
