import Regular

/-! # Scanning from a chosen increment of a numerical prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

theorem Ordered.step (o : Ordered A) (h : Goes B A) : Ordered B := by
  obtain ⟨s,rfl⟩ := o.represent
  obtain ⟨t,_,rfl⟩ := table_step h
  exact code_ordered t

/-- The controller made by incrementing digit m. -/
structure Rise (A G : Table) (m K q r : Nat) : Prop where
  peak : Peak G m K q r
  width : G.n = m+1
  ordered : Ordered G
  start : peak.down = A.take (m+1)

theorem Ordered.rise (o : Ordered A) (l : 0 < m) (b : m < A.n) :
    ∃ G K q r, Rise A G m K q r := by
  obtain ⟨G,K,q,r,p,t,w,e⟩ := o.grow b l
  exact ⟨G,K,q,r,p,w,t,e⟩

namespace Rise
variable (h : Rise A G m K q r)
include h

theorem same : Same h.peak.down A (m+1) := by rw [h.start];exact take_same _ _

theorem pre : Same G A m := h.peak.down_same.symm.trans (h.same.restrict (Nat.le_succ _))

theorem bound_col : m < A.n := by
  have t := h.peak.down_n
  rw [h.start,take_n] at t;omega

theorem higher : Short A m G m m := h.same.short h.peak.short

theorem change (s : Same X A (m+1)) (w : m < X.n) : Rise X G m K q r :=
  ⟨h.peak,h.width,h.ordered,h.start.trans (s.symm.cuts h.bound_col w)⟩

theorem below (s : Same B A m) (z : Short A m B m m) (o : Ordered B) (t : B.n = m+1) :
    Comes G B := by
  have e := s.trans h.pre.symm
  exact (h.peak.next e (h.same.symm.short z) o).comes e.symm h.ordered o h.width t

theorem unique (b : Rise A B m i j a) : G = B := by
  have t := h.below b.pre b.higher b.ordered b.width
  have u := b.below h.pre h.higher h.ordered h.width
  rcases t with t|t
  · exact t
  rcases u with u|u
  · exact u.symm
  exact False.elim ((desc_lt t).asymm (desc_lt u))

/-- Enough columns of the periodic stream to compare with the whole input. -/
theorem stream : ∃ Z, Ordered Z ∧ A.n ≤ Z.n ∧ Same Z A (m+1) ∧
    Slide Z Z r (m-r) (A.n+1) ∧ Desc Z G := by
  obtain ⟨Z,w,b,Y,t,s⟩ := h.peak.move h.width (A.n+2)
  have l := h.peak.left
  have z := t.period l (Nat.succ_pos 0) (Nat.le_refl (A.n+2))
  rw [Nat.one_mul] at z
  have u := Nat.le_mul_of_pos_right (A.n+1) (Nat.sub_pos_of_lt l)
  have len : A.n+(m-r)+1 ≤ border m r (A.n+2) := by
    unfold border; rw [Nat.succ_mul];omega
  have v : A.n+1 ≤ border m r (A.n+1)+1 := by unfold border;omega
  have b' := h.bound_col
  have e : A.n ≤ Z.n := by omega
  refine ⟨Z,h.ordered.step w,e,(s.restrict (by omega)).trans (t.start.trans h.same),?_,.single w⟩
  apply ((z.restrict v).congr (s.symm.restrict (by omega))).same s.symm
  intro i hi
  change push _ _ _ < _
  unfold push;split <;> omega

end Rise

/-- The return based at r reaches m, with the first excess at t. -/
def Excess (A : Table) (r m t : Nat) :=
  ∃ d j, r+d = m ∧ j+d = t ∧ Over A r d j

theorem Excess.start (v : Excess A r m t) : m < t := by
  obtain ⟨_,_,rfl,rfl,h⟩ := v
  exact Nat.add_lt_add_right h.start _

theorem Excess.bound_end (v : Excess A r m t) : t < A.n := by
  obtain ⟨_,_,_,rfl,h⟩ := v;exact h.bound_end

theorem Excess.period (v : Excess A r m t) : Over A r (m-r) (t-(m-r)) := by
  obtain ⟨_,_,rfl,rfl,h⟩ := v
  simpa using h

theorem Excess.change (v : Excess A r m t) (s : Same B A (t+1)) : Excess B r m t := by
  obtain ⟨d,j,b,rfl,h⟩ := v
  exact ⟨d,j,b,rfl,h.change s⟩

end OneY.Normalization.Table
