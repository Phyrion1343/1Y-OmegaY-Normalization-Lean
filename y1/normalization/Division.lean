import LowerMove

/-! # The full split operation on a numerical table -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

/-- An ordered split, with its last-column bound stated for every
choice of witnesses for the original peak. -/
structure Division (A B : Table) (a H g x : Nat) : Prop where
  high : EndAt A a H g x
  valid : Ordered B
  rank : B.rho = A.rho
  width : B.n = A.n+1
  same : Same B A (a+1)
  link : B H g a (a+1)
  cap : ∀ {k q}, B k q a (a+1) → k < H ∨ k = H ∧ q ≤ g
  slide : Slide A B a 1 x
  end_path : Touch B (a+1) (x+1)
  skipped : ∃ S, Ins S A (a+1) (x-a) ∧ Ins S B (a+1) (x+1-a)
  lower : ∀ {K r y} (p : Peak (A.take (x+1)) x K r y),
    ∃ k q i, ∃ b : Peak (B.take (x+1+1)) (x+1) k q i, ShiftCover p.down b.down a 1
  data : ∃ Y T D K r y k q i, ∃ p : Peak (A.take (x+1)) x K r y, ∃ b : Peak T (x+1) k q i,
    B.take (x+1+1) = T ∧ Clone (A.take (x+1)) Y a H g ∧
    Slice p T D Y a 1 ∧ Joint A T D b a K r y


theorem Ins.original {C : Table} (a' : Ins A B a n) (b : Ins C B a n) : A = C := by
  apply Table.ext (by have := a'.width;have := b.width;omega)
  intro k q i j _
  exact a'.rel.symm.trans b.rel

/-- Input-output conditions for a split. These only concern the diagram
and the suffix cut, without rank or reachability of the output. -/
structure SplitAt (A B : Table) (a H g x : Nat) : Prop where
  high : EndAt A a H g x
  skipped : ∃ S, Ins S A (a+1) (x-a) ∧ Ins S B (a+1) (x+1-a)
  data : ∃ Y T D K r y k q i, ∃ p : Peak (A.take (x+1)) x K r y, ∃ b : Peak T (x+1) k q i,
    B.take (x+1+1) = T ∧ Clone (A.take (x+1)) Y a H g ∧
    Slice p T D Y a 1 ∧ Joint A T D b a K r y

theorem Division.shape (d : Division A B a H g x) : SplitAt A B a H g x :=
  ⟨d.high,d.skipped,d.data⟩

theorem SplitAt.checked (o : Ordered A) (u : SplitAt A B a H g x) : Division A B a H g x := by
  obtain ⟨e,⟨R,a',i'⟩,Y,T,D,K,r,y,k,q,i,p,b,ty,c,h,j⟩ := u
  have l := e.1.path.lt
  have pre : Same (A.take (x+1)) A (x+1) := take_same _ _
  have high := e.1.change pre
  obtain ⟨S,B',s,t,ord,eq⟩ := apply_clone b h c j rfl o e
  have e' := a'.original s
  subst R
  have st : Same B T (x+1+1) := by rw [← ty];exact (take_same _ _).symm
  have ins := t.ins
  rw [h.width,show x+1+1-(a+1) = x+1-a by omega] at ins
  have bb := i'.unique ins (by
    rw [show a+1+(x+1-a) = x+1+1 by omega]
    have z := t.start
    rw [h.width] at z
    exact st.trans z.symm)
  subst B'
  have p' : Same B Y (x+1) := (st.restrict (Nat.le_succ _)).trans h.end'
  refine ⟨e,ord,eq,by rw [s.width,i'.width];omega,
    ((p'.restrict (Nat.succ_le_succ (Nat.le_of_lt l))).trans c.same).trans (pre.restrict (Nat.le_succ_of_le l)),
    (p' (Nat.succ_lt_succ l)).mpr c.link,
    fun z' => c.cap ((p' (Nat.succ_lt_succ l)).mp z'),?_,
    (h.clone_path c high (o.trim _)).change st (Nat.lt_succ_self _),⟨S,s,i'⟩,?_,
    ⟨Y,T,D,_,_,_,_,_,_,p,b,ty,c,h,j⟩⟩
  · apply (h.slide.congr (pre.restrict (Nat.le_succ _))).same st.symm
    intro i g'
    change push _ _ _ < _
    unfold push;split <;> omega
  intro K' r' y' p'
  rw [ty]
  obtain ⟨rfl,rfl,rfl⟩ := p.unique p'
  exact ⟨k,q,i,b,h.lower_move b j⟩

theorem Division.build (o : Ordered A) (e : EndAt A a H g x)
    (v : g = a ∨ A H g g a) : ∃ B, Division A B a H g x := by
  have u := e.1.path
  have w := u.bound
  have l := u.lt
  let F := A.take (x+1)
  have width : F.n = x+1 := Nat.min_eq_left w
  have pre : Same F A (x+1) := take_same _ _
  have high := e.1.change pre
  rcases split_last F x with z|⟨K,r,y,p⟩
  · obtain ⟨_,_,h⟩ := high.path
    exact False.elim (z h)
  obtain ⟨Y,c⟩ := Clone.build (by rw [width];omega : a < F.n) (K:=H) (R:=g)
    (v.imp_right (pre (Nat.lt_succ_of_lt l)).mpr)
  obtain ⟨T,D,k,q,i,b,h,j⟩ := c.adjust p (o.trim _) width l A
  obtain ⟨S,B,s,t,ord,eq⟩ := apply_clone b h c j rfl o e
  refine ⟨B,SplitAt.checked o ⟨e,⟨S,s,?_⟩,Y,T,D,_,_,_,_,_,_,p,b,?_,c,h,j⟩⟩
  · have r' := t.ins
    rwa [h.width,show x+1+1-(a+1) = x+1-a by omega] at r'
  · have z := t.prefix
    rwa [t.len,h.width] at z

namespace Division
variable (d : Division A B a H g x)
include d

theorem left : a < x := d.high.1.path.lt
theorem size : x < A.n := d.high.1.path.bound

theorem earlier (l : i < a) : B k q i (a+1) ↔ B k q i a :=
  (shift_anchor d.slide d.left l).trans (d.same (Nat.lt_succ_self _)).symm

theorem move (l : a ≤ j) (u : j < x) :
    ShiftCover (A.take (j+1)) (B.take (j+1+1)) a 1 := by
  have w := d.size
  apply Slide.cover _ l (Nat.min_eq_left (by omega)) (by rw [take_n,d.width];omega)
  apply ((d.slide.restrict u).congr (take_same A (j+1)).symm).same (take_same B _).symm
  intro i e
  change push _ _ _ < _
  unfold push;split <;> omega

theorem path (l : a < j) (u : j ≤ x) : Touch B (a+1) (j+1) :=
  d.valid.interval d.end_path (Nat.succ_lt_succ l) (Nat.succ_le_succ u)

end Division

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Division.build
