import CutSlide

/-! # Changing the two inserted copies one at a time -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C D S T U V W X Z : Table} {k q i j m n d e x y K g L : Nat} {f : Stretch}

theorem Ins.unique (a : Ins S A m d) (b : Ins S B m d) (u : Same A B (m+d)) :
    A = B := (a.cmp b u (Same.refl _ _) a.size).eq a.width b.width

/-- Two independent insertions, in the opposite order. -/
theorem Ins.flip (a : Ins T W m d) (b : Ins V T n e) (l : m ≤ n) :
    ∃ N, Ins V N m d ∧ Ins N W (n+d) e := by
  have wn := a.width
  have tn := b.width
  have bn := b.size
  have r : Free W (n+d) e := by
    intro k q i j u v s z
    rw [show i = push m d (i-d) by rw [push_right _ (by omega : m ≤ i-d)]; omega,
        show j = push m d (j-d) by rw [push_right _ (by omega : m ≤ j-d)]; omega] at z
    have c := a.free.undo (root z)
    have w := a.rel (k:=k) (q:=pull m d q) (i:=i-d) (j:=j-d)
    rw [c] at w
    exact b.free (by omega) (by omega) (by omega) (w.mp z)
  obtain ⟨N,h⟩ := r.omit (by omega)
  have s := h.width
  refine ⟨N,⟨by omega,by omega,?_,?_⟩,h⟩
  · have sq (j : Nat) : push (n+d) e (push m d j) = push m d (push n e j) := by
      unfold push; repeat' split
      all_goals omega
    intro k q i j _
    rw [← h.rel,sq,sq,sq,a.rel,b.rel]
  · intro k q i j u v t z
    have w := h.rel.mpr z
    rw [push_left e (by omega : i < n+d)] at w
    exact a.free u v (by unfold push; split <;> omega) w

theorem slide_rebase (s : Slide A W y d A.n) (w : W.n = A.n+d) (l : y < m)
    (a : m ≤ A.n) : Rebase A W (Stretch.shift y d) m := by
  refine ⟨a,w.trans (push_right _ (by omega : y ≤ A.n)).symm,
    (Stretch.linear_shift y d).sub (Nat.le_of_lt l),s,?_⟩
  intro k q i j b e
  exact Stretch.shift_thin (Nat.lt_of_lt_of_le l b) d (lt e)

theorem Virtual.rebase {p : Peak S x K g y} (v : Virtual p V) (s : S.n = x+1)
    (a : y < m) (b : m ≤ x) : Rebase S V (Stretch.shift y (x-y)) m :=
  slide_rebase (by rw [s]; exact v.packed) (by rw [v.width,s]; omega) a (by omega)

theorem Ins.join (c : Ins T Z m d) (b : Rebase A T f m) (u : m ≤ f m) :
    Rebase A Z ((Stretch.shift m d).comp f) m :=
  b.comp (c.rebase.later u b.before)

theorem Ins.align (c : Ins T Z m d) (b : Rebase A T (Stretch.shift y e) m)
    (l : y < m) :
    Rebase A Z ((Stretch.shift m d).comp (Stretch.shift y e)) m :=
  c.join b (by change m ≤ push y e m; rw [push_right _ (Nat.le_of_lt l)]; omega)

def twice (y L m d : Nat) : Stretch := (Stretch.shift m d).comp (Stretch.shift y L)
theorem twice_cut (l : y < m) : (twice y L m d).up m = m+L+d := by
  change push m d (push y L m) = _
  rw [push_right _ (Nat.le_of_lt l),push_right _ (by omega : m ≤ m+L)]

/-- W carries two copies of the left private segment, U two of the right one.
H uses left then right. For the second position all three base tables
are rebased by the same map f. For the first position we have a common
suffix T containing the right private copy. -/
theorem mix (a : Ins S A m d) (b : Ins S B m e) (w : S.n = x+1) (l : m ≤ x)
    (p : Peak S x K g y) (before : y < m)
    (aw : Virtual (a.peak l p) W) (bu : Virtual (b.peak l p) U) :
    ∃ H T N, Ins T H m d ∧ Ins T U m e ∧ Same T p.down (x+1) ∧
      Same H A (m+d) ∧ Same U B (m+e) ∧
      Ins N W ((twice y (x-y) m d).up m) d ∧ Ins N H ((twice y (x-y) m d).up m) e ∧
      Rebase S N (twice y (x-y) m d) m ∧ Rebase A W (twice y (x-y) m d) m ∧
      Rebase B H (twice y (x-y) m d) m ∧
      (∃ V, Virtual p V ∧ Ins V N m d ∧ Same N A (m+d)) ∧
      Slide B T y (x-y) (x+e+1) ∧ T.n = x+e+(x-y)+1 := by
  obtain ⟨V,Z,v,zw,vz,az⟩ := a.outside_virtual l p aw before
  obtain ⟨V',T,v',tu,vt,bt⟩ := b.outside_virtual l p bu before
  have ve : V = V' := by
    have eq : y+(x-y) = x := Nat.add_sub_of_le (Nat.le_of_lt p.left)
    exact (slide_same v.packed v'.packed p.left
      (by rw [eq]; exact v.start.trans v'.start.symm)).eq v.width v'.width
  subst V'
  have sa : Same W A (m+d) :=
    (aw.start.restrict (by omega)).trans ((a.peak l p).down_same.restrict (by omega))
  have sb : Same U B (m+e) :=
    (bu.start.restrict (by omega)).trans ((b.peak l p).down_same.restrict (by omega))
  have ts : Same T p.down (x+1) :=
    (vt.same.restrict (by omega)).trans v.start
  have at' : Same A T m :=
    a.same.trans ((p.down_same.symm.restrict l).trans (ts.symm.restrict (by omega)))
  obtain ⟨H,th,ha⟩ := Ins.build at' (d:=d) (by rw [a.width]; omega) tu.size
  obtain ⟨N,vn,nw⟩ := zw.flip vz (by omega)
  obtain ⟨N',vn',nh⟩ := th.flip vt (by omega)
  have nn : N = N' := vn.unique vn' <|
    (nw.same.symm.restrict (by omega)).trans ((sa.trans ha.symm).trans
      (nh.same.restrict (by omega)))
  subst N'
  refine ⟨H,T,N,th,tu,ts,ha,sb,?_,?_,vn.align (v.rebase w before l) before,?_,?_,⟨V,v,vn,(nw.same.symm.restrict (by omega)).trans sa⟩,bt,by rw [vt.width,v.width]; omega⟩
  · rw [twice_cut before]; exact nw
  · rw [twice_cut before]; exact nh
  · have aw' : A.n = x+d+1 := by rw [a.width,w]; omega
    exact zw.align (slide_rebase (by rw [aw']; exact az)
      (by have := vz.width; rw [v.width] at this; omega) before (by omega)) before
  · have bw' : B.n = x+e+1 := by rw [b.width,w]; omega
    exact th.align (slide_rebase (by rw [bw']; exact bt)
      (by have := vt.width; rw [v.width] at this; omega) before (by omega)) before

end OneY.Normalization.Table
