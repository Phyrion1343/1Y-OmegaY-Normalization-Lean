import Erase
import Stages

/-! # Selecting a prefix of a retained branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A S F G X Y Z T D : Table} {x y b a m d k q K r n i j u v : Nat}

theorem Accept.branch (i : Ins S A m d) (o : Ordered A) (w : T.n = x+1)
    (s : Same T A (m+d+1)) (t : Touch T (m+d) x) (ot : Ordered T) :
    Accept S T m := by
  intro j v l z a' _
  rw [w] at z
  rcases Nat.lt_or_ge (m+d) j with b'|b'
  · exact allows_touch (ot.interval t b' (Nat.le_of_lt_succ z)) (by omega) S v
  exact (i.allowed o l (by rw [push_right _ a'];omega)).change s (by omega)

theorem Slice.retain_path {p : Peak F x K r y} (h : Slice p T D Y a d)
    (s : Same F X x) (u : Short X x F x x) (o : Ordered X)
    (old : Touch X a x) (later : Touch X b (x+d))
    (bw : b ≤ a+d) (pre : Same T X (x+d)) : Touch T b (x+d) := by
  have f : AtMost X p.down x := p.floor s.symm u o
  obtain ⟨i,l,z⟩ := f.promote (s.symm.trans p.down_same.symm) old
  obtain ⟨k,q,e⟩ := z
  have w := (shift_image h.floor (Nat.lt_succ_self _)).mpr e
  rw [push_right _ l,push_right _ (Nat.le_of_lt h.cut)] at w
  obtain ⟨j,g,z'⟩ := h.above.promote h.start (touch w)
  rcases Nat.eq_or_lt_of_le (show b ≤ j by omega) with v|v
  · rwa [v]
  exact ((o.interval later v (Nat.le_of_lt z'.lt)).change pre z'.lt).trans z'

/-- T can be used as the old prefix when the comparison is made
at the direct child b. -/
structure Available (A T : Table) (b j : Nat) : Prop where
  ordered : Ordered T
  length : T.n = j+1
  common : Same T A j
  path : Touch T b j
  credit : Credit A T b

theorem Available.more (o : Ordered A) (s : A.take (j+1) = X)
    (t : Touch X b j) (g : Touch A b (j+1)) : Available A X b j := by
  subst X
  have w := g.bound
  have l := t.lt
  refine ⟨o.trim _,Nat.min_eq_left (by omega),(take_same _ _).restrict (Nat.le_succ _),t,?_⟩
  have e : b+(j+1-b) = j+1 := by omega
  have z := Credit.copy (T:=A) (m:=b) (d:=j+1-b) (by omega) (by rw [e];exact g)
  rwa [e] at z

theorem Available.less (s : A.take (j+1) = X) (w : X.n = j+1)
    (o : Ordered X) (p : Peak X j K r y) (t : Touch p.down b j) :
    Available A p.down b j := by
  subst X
  rw [take_n] at w
  exact ⟨o.down p,p.down_n,p.down_same.trans ((take_same _ _).restrict (Nat.le_succ _)),
    t,Credit.lowered (by omega) p t⟩

theorem Available.accept (h : Available A T (m+d) j) (i : Ins S A m d) (o : Ordered A) :
    Accept S T m :=
  Accept.branch i o h.length (h.common.restrict h.path.lt) h.path h.ordered

theorem Available.above (h : Available A T b j)
    (l : a < b) (m' : b ≤ m) (w : G.n = m+1)
    (pre : Same A G m) (v : Comes G F) :
    Uniform (A.take (a+1+(b-(a+1)))) F (a+1) := by
  have hw := h.credit
  obtain ⟨_,_,k',_⟩ := hw
  rw [Nat.add_sub_of_le l, (pre.restrict m').cuts k'.size (by omega)]
  exact (v.cut (by omega)).uniform _

end OneY.Normalization.Table
