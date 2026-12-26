import SeamBound
import Splice

/-! # Replacing a saturated column by the shifted front seam -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z : Table} {x a d K r g i k q : Nat}

local notation "H" => Stretch.shift a d

namespace Saturated
variable {p : Peak A x K g a}

theorem replace (t : Saturated p X d) :
    ∃ Z, Z.n = x+d+1 ∧ Same Z X (x+d) ∧ Slide p.down Z a d (x+1) :=
  let v := (t.slide.congr p.down_same.symm).next_packed
  let w : (H).up x = x+d := push_right _ (Nat.le_of_lt p.left)
  ⟨_,congrArg Nat.succ w,by rw [← w];exact Packed.next_same _,v⟩

theorem keep_right (t : Saturated p X d) (u : Same Z X (x+d))
    (v : Slide p.down Z a d (x+1)) (l : a+d ≤ i)
    (w : X k q i (x+d)) (ne : ¬ (i = a+d ∧ k = K ∧ q = g)) :
    Z k q i (x+d) := by
  obtain ⟨ad,b⟩ := t.tail l w ne
  have e : (H).up x = x+d := push_right _ (Nat.le_of_lt p.left)
  have f : (H).dn i < x :=
    Stretch.shift_thin p.left d (by rw [e];exact lt w)
  have j : (H).up ((H).dn i) < x+d := e ▸ (H).strict f
  have g' := Nat.lt_of_le_of_lt ((H).mono ((H).dn_mono (le w))) j
  rw [← e]
  exact (v (Nat.lt_succ_self _) f).mpr ⟨(admit_same u j g').mpr ad,b⟩

theorem hit (_t : Saturated p X d) (v : Slide p.down Z a d (x+1)) (link : A K r r g) :
    Z K r (a+d) (x+d) := by
  have rg := lt link
  have ra := Nat.lt_of_lt_of_le rg p.root_le
  have bit : p.down K r a x :=
    (p.right_iff (Nat.le_refl _)).mpr ⟨refine p.bit link,by omega⟩
  have z := (shift_image v (Nat.lt_succ_self x)).mpr bit
  rw [push_left _ ra,push_base,push_right _ (Nat.le_of_lt p.left)] at z
  exact z

/-- Under the insertion at r, the old saturated row serves as the
proxy. At every higher level and every strictly later root there is
no demand in the original lowered column. -/
theorem proxy {b : Rebase A B (Stretch.shift g 1) (a+1)}
    (t : Saturated p X d) (c : Rebase X Y (Stretch.shift g 1) (a+1))
    (lin : (Stretch.shift g 1).Linear a)
    (l : B K g g ((Stretch.shift g 1).up g))
    (s : Saturated (b.peak p.left p) Y d)
    (u : Same Z Y ((Stretch.shift g 1).up x+d))
    (v : Slide (b.peak p.left p).down Z ((Stretch.shift g 1).up a) d
      ((Stretch.shift g 1).up x+1)) :
    Proxy t.active Z (Stretch.shift g 1).up g := by
  let f := Stretch.shift g 1
  have ax := p.left
  have ea := add_on lin (Nat.le_refl _) d
  have ex := add_on lin (Nat.le_of_lt ax) d
  constructor
  · rw [ea,ex];exact s.hit v l
  intro k q i h z
  have lo := t.active.right_low h z
  obtain ⟨w,n⟩ := (t.active.right_iff h).mp z
  constructor
  · have a' := c.injects.apply w
    rw [ex] at a' ⊢
    apply s.keep_right u v (by rw [← ea]; exact f.mono h) a'
    rw [← ea]
    rintro ⟨i',e',g'⟩
    exact n ⟨f.injective i',e',f.injective g'⟩
  · rcases lo with u'|⟨e,w'⟩
    · exact .inl u'
    · exact .inr ⟨e,by change push g 1 q < g; rwa [push_left _ w']⟩

end Saturated
namespace Scene
variable {m n : Nat} {P Q : Scene m n} {p : Peak P.rhs x K r P.a}

theorem finish_splice {C : Table} (l : Ins Q.S C Q.m m)
    (a' : Nat) (eq : a' = Q.a) (v : Peak Q.rhs x K r a')
    (cap : Controlled Q.rhs Q.lhs a' d) (rows : Supports Q Q.lhs d) (ax : a' < x)
    (w : Q.rhs.n = x+1) (len : (Q.useLeft l).lhs.n = x+d+1)
    (sm : Same (Q.useLeft l).lhs Q.lhs (x+d))
    (sl : Slide v.down (Q.useLeft l).lhs a' d (x+1)) (dp : 0 < d) :
    C.rho ≤ Q.B.rho := by
  subst a'
  have same := sm.restrict (show Q.a+d+1 ≤ x+d by omega)
  have ln : Q.lhs.n = x+d+1 := Q.lenL.trans (((Q.useLeft l).lenL).symm.trans len)
  exact (Q.useLeft l).shifted (cap.swap_target (by rw [ln];omega) same) v w ax dp len sl
    (rows.replace_seam l v ax sm len sl)

theorem local_remedy (t : Saturated p P.lhs d)
    (ctrl : Controlled P.rhs P.lhs P.a d) (sup : Supports P P.lhs d)
    {c : Nat} (guard : Guard P r K c) :
    Remedy P.A P.B r K := by
  let f := Stretch.shift r 1
  obtain ⟨Q,h⟩ := pin_exists guard.lt K
  have b : Rebase P.rhs Q.rhs f (P.a+1) := h.maps.right
  have z : Rebase P.lhs Q.lhs f (P.a+1) := h.maps.left
  have lin : f.Linear P.a := h.maps.linear
  have eq : f P.a = Q.a := h.anchor
  have pre : Same Q.lhs Q.rhs (f P.a+1) := by rw [eq];exact Q.leftS.trans Q.rightS.symm
  have s := t.after b z lin pre (h.gap t.link)
  have cap := ctrl.change b z lin
  have rows := sup.transfer (h.respects t.link)
  obtain ⟨T,len,sm,sl⟩ := s.replace
  have ax := f.strict p.left
  have a' : Q.m ≤ f x+d := by change Q.a+1 ≤ _;omega
  have w : T.n = Q.m+m := len.trans (s.right.symm.trans Q.lenL)
  obtain ⟨C,l,e⟩ := replace_left ((sm.restrict a').trans Q.leftS) w
  subst T
  have g : Q.rhs K r r (f r) := by
    have g' : f r < Q.rhs.n := by
      rw [s.left]
      exact Nat.lt_succ_of_lt (f.strict (Nat.lt_of_le_of_lt p.root_le p.left))
    exact take_bit.mpr ⟨by rwa [Q.lenR] at g',by rw [show f r = r+1 from push_base _ _];exact h.right.link⟩
  have pr := t.proxy (b:=b) z lin g s sm sl
  have lower : P.A.rho ≤ C.rho :=
    h.weaken guard t.active (by unfold Scene.m;have := t.positive;omega) t.right l
      (by rw [add_on lin (Nat.le_of_lt p.left)];exact sm) pr
  have upper := finish_splice l _ eq (b.peak p.left p) cap rows ax s.left len sm sl t.positive
  exact ⟨Q.B,h.right.moved,h.right.same.symm,h.right.cap,le_trans lower upper⟩

end Scene

namespace Scene
variable {m n : Nat} {P Q : Scene m n} {p : Peak P.rhs x K r P.a}

theorem on_position (a' : Nat) (eq : a' = Q.a) (v : Peak Q.rhs x K r a')
    (t : Saturated v Q.lhs d) (ctrl : Controlled Q.rhs Q.lhs a' d)
    (sup : Supports Q Q.lhs d) {c : Nat} (guard : Guard Q r K c) :
    Remedy Q.A Q.B r K := by
  subst a'
  exact local_remedy t ctrl sup guard

theorem saturated_le (t : Saturated p P.lhs d) (ctrl : Controlled P.rhs P.lhs P.a d)
    (sup : Supports P P.lhs d) (proper : Proper P) (high : High P r K) :
    P.A.rho ≤ P.B.rho := by
  apply high.compare
  refine ⟨proper,p.root_le.trans_lt (Nat.lt_succ_self _),?_⟩
  intro Q f c w v
  have j := w.maps
  have pre := w.window.same.symm
  have sat := t.after j.right j.left j.linear pre (sup.within w Q.rightS)
  exact on_position _ j.at_a _ sat (ctrl.change j.right j.left j.linear)
    (sup.transfer (w.respects t.positive)) v

theorem saturated_equal (t : Saturated p P.lhs d)
    (ctrl : Controlled P.rhs P.lhs P.a d) (sup : Supports P P.lhs d)
    (proper : Proper P) (high : High P r K)
    (lower : Covered p P.lhs P.a d) : P.A.rho = P.B.rho :=
  le_antisymm (saturated_le t ctrl sup proper high)
    (P.swap.covered lower sup.swap t.positive)

end Scene

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Scene.saturated_equal
