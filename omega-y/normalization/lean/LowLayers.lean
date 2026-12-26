import LowBranch

/-!
# Free positions and closure under passage to a lower layer
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row} {k : Nat}

theorem next_band (n : F.Normal) (g : Occurs F x b) (s : Short b) (l : k ≤ b.coeff 1) :
    ∃ a, Short a ∧ a.coeff 1 = k ∧ Occurs F x a := by
  induction k with
  | zero =>
    refine ⟨1,?_,?_,bottom n x,rfl,Nat.zero_lt_one,bottom_height _ _⟩
    · intro i h
      exact (Row.coeff_nat 1 i).trans (if_neg (by omega))
    exact (Row.coeff_nat 1 1).trans (if_neg (by decide))
  | succ k ih =>
    obtain ⟨a,g',r,w⟩ := ih (by omega)
    have t : Short (Row.bump a 1) := fun i h => (Row.coeff_bump_high h).trans (g' i h)
    have e : (Row.bump a 1).coeff 1 = k+1 := by rw [Row.coeff_bump_at,r]
    refine ⟨_,t,e,g.all_coefficients n (t.stem s) (by rw [e]; exact l)
      (fun _ h => Row.coeff_bump_low h) ?_⟩
    exact (w.one n.toOrdered).trans (Row.lt_bump _ _).le

theorem band_port (n : F.Normal) (g : Occurs F x b) (s : Short b) (l : k ≤ b.coeff 1) :
    ∃ a, Short a ∧ a.coeff 1 = k ∧ Port F a x := by
  obtain ⟨a,t,c,o⟩ := next_band n g s l
  obtain ⟨y,h,r⟩ := o.peak 0
  refine ⟨Row.bump y 0,?_,?_,h.occurs.ready n,h.missing⟩
  · intro i hi
    rw [Row.coeff_bump_high (show 0 < i by omega),← r i (by omega),t _ hi]
  rw [Row.coeff_bump_high (by decide : 0 < 1),← r _ (by decide),c]

theorem lower_port (n : F.Normal) (s : Short b) (h : Ready F b x)
    (l : k < b.coeff 1) :
    ∃ a, Short a ∧ a.coeff 1 = k ∧ Port F a x := by
  obtain ⟨u,c,p,d,rfl⟩ := h
  apply band_port n (show Occurs F x (F.height u) from ⟨u,c,p.real,rfl⟩)
    (s.mono p.lt.le)
  rcases lt_trichotomy d 1 with r | rfl | r
  · rw [Row.coeff_bump_high r] at l
    exact l.le
  · rwa [Row.coeff_bump_at,Nat.lt_succ_iff] at l
  rw [Row.coeff_bump_low r] at l
  omega

theorem Trace.lower (s : Trace F b q i j) (n : F.Normal) (t : Short b)
    (l : k < b.coeff 1) : Bit F k i.val i.val j.val := by
  obtain ⟨a,g,e,p⟩ := lower_port n t (s.right.ready n).1 l
  have h : a < b := Row.lt_iff.mpr ⟨1,g.stem t,e.trans_lt l⟩
  exact ⟨i,i,j,a,rfl,rfl,rfl,g,e,p,.inl rfl,s.right.descend n p.1 h⟩

theorem earlier (n : F.Normal) (s : Port F b q) (d : Stem 0 a b)
    (o : Occurs F q a) : a < b := by
  by_contra! l
  exact s.2 (o.all_coefficients n d.symm (d.symm.coeff_le l) (by omega) (s.above n).le)

theorem Trace.refine (s : Trace F b q i j) (h : Trace F a r r q)
    (n : F.Normal) (d : Stem 0 a b) : Trace F a r i j := by
  have e := earlier n s.port d (h.right.occurs n)
  have a' := (h.right.ready n).2
  rcases s.left with eq|p
  · subst q
    exact ⟨h.port,.inr h.right,s.right.descend n a' e⟩
  have u := p.descend n a' e
  exact ⟨h.port,.inr (h.right.trans u),s.right.descend n (u.ready n).2 e⟩

theorem Trace.root (s : Trace F a q i j) : Trace F a q q j :=
  ⟨s.port,.inl rfl,s.full⟩

end OmegaY.Normalization.Low
