import ScaleCredit

/-!
Retaining the direct child of the controller root: the projected prefix may be inserted ahead of the branch.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
theorem Comes.cut (v : Comes G F) (l : b < G.n) : Desc (G.take b) F := by
  rcases v with rfl|v
  · exact desc_take l
  exact Relation.TransGen.trans (desc_take l) v

theorem Accept.branch (i : Ins S A m d) (o : Ordered A) (w : T.n = x+1)
    (s : Same T A (m+d+1)) (t : Touch T (m+d) x) (ot : Ordered T) :
    Accept S T m := by
  intro j v l z a' _
  rw [w] at z
  rcases Nat.lt_or_ge (m+d) j with b'|b'
  · exact allows_touch (ot.interval t b' (Nat.le_of_lt_succ z)) (by omega) S v
  exact (i.allowed o l (by rw [push_right a'];omega)).change s (by omega)

theorem Slice.retain_path {p : Peak F x K y} (h : Slice p T D Y a d)
    (s : Same F X x) (u : Short X x F x x) (o : Ordered X)
    (old : Touch X a x) (later : Touch X b (x+d))
    (bw : b ≤ a+d) (pre : Same T X (x+d)) : Touch T b (x+d) := by
  have f : AtMost X p.down x := p.no_between s.symm o u
  obtain ⟨i,l,z⟩ := f.promote (s.symm.trans p.down_same.symm) old
  obtain ⟨k,e⟩ := z
  have w := h.floor.carry (Nat.lt_succ_self _) e
  rw [push_right l,push_right (Nat.le_of_lt h.cut)] at w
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
  refine ⟨o.take _,Nat.min_eq_left (by omega),(take_same _ _).restrict (Nat.le_succ _),t,?_⟩
  have e : b+(j+1-b) = j+1 := by omega
  have z := Credit.copy (T:=A) (m:=b) (d:=j+1-b) (by omega) (by rw [e];exact g)
  rwa [e] at z

theorem Available.less (s : A.take (j+1) = X) (w : X.n = j+1)
    (o : Ordered X) (p : Peak X j K y) (t : Touch p.down b j) :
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

theorem retain_change {p : Peak F x K y} (h : Slice p T D Y a d)
    (width : D.n = x+d+1) (hit : Touch T a (a+d))
    (o : Ordered A) (t : Available A T b (x+d)) (z : Child A a b)
    (f : Ordered F) (old : Same F A x) (adv : Short A x F x x)
    (top : Secured A T b a d) (safe : Protected A T b x a d K y)
    (bm : b ≤ m) (w : G.n = m+1) (pre : Same A G m) (v : Comes G F) :
    ∃ S W, Ins S A (a+1) (b-(a+1)) ∧ Paste S F W (a+1) ∧ Change A W x := by
  have l := z.path.lt
  have g := h.cut
  have e : a+1+(b-(a+1)) = b := Nat.add_sub_of_le l
  obtain ⟨S,i⟩ := (z.free o).omit (by rw [e];exact Nat.le_of_lt z.path.bound)
  obtain ⟨W,j'⟩ := Paste.build ((old.restrict g).trans i.same) (by rw [h.left];omega) i.size
  have ord : Ordered W := by
    apply j'.project i g o f h.left old adv
    rw [e]
    rcases Nat.lt_or_ge b x with a'|a'
    · right
      exact (t.ordered.interval t.path a' (by omega)).change t.common.symm (by have := h.pos;omega)
    exact .inl a'
  obtain ⟨v',v''⟩ := j'.advance old adv h.left
  refine ⟨S,W,i,j',ord,v',v'',?_⟩
  rw [← e] at t top safe
  apply t.credit.retain i j'.ins
  · rw [j'.prefix]
    rw [e] at t
    exact t.above l bm w pre v
  intro u P ps pa pw pt
  have os := i.ordered o
  have ob : Ordered P.B := P.right.paste_ordered (by rw [ps];exact os)
    (show Ordered P.rhs by rw [pt];exact t.ordered)
    (show Accept P.S P.rhs P.m by rw [ps,pt];unfold Scene.m;rw [pa];exact t.accept i o)
  have fl : F = P.lhs := by unfold Scene.lhs Scene.m;rw [pa,pw,j'.prefix]
  refine Scene.retained h ⟨by rw [pw];exact ord,ob⟩ f width fl pt.symm pa.symm ?_ ?_ hit
  · rw [ps]
    exact top.omit i
  rw [ps]
  intro ey deg e' n'
  have rl := p.root_le
  exact fun risk => safe ey deg e' n' ((i.risk (by omega : K.q < a+1)).mp risk)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.retain_change
