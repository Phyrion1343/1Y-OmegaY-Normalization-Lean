import Alert

/-! # Replacing the entire unretained branch at a first mismatch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A F X D Y S Z G W : Table} {m K r x a d y k q z n b j L g : Nat}

structure Change (A W : Table) (x : Nat) : Prop where
  valid : Ordered W
  old : Same W A x
  advance : Short A x W x x
  rank : W.rho = A.rho

theorem Paste.project (p : Paste S F W (a+1)) (i : Ins S A (a+1) n)
    (_l : a < x) (o : Ordered A) (f : Ordered F) (w : F.n = x+1)
    (s : Same F A x) (u : Short A x F x x)
    (g : x ≤ a+1+n ∨ Touch A (a+1+n) x) : Ordered W :=
  p.ordered (i.ordered o) f (Accept.project i o s w u g)

/-- If the original branch is entirely removed, either its first seam
is the moved lower bound or it is the special saturated return. -/
def Erase (A X D : Table) (u : Peak X (x+d) k q z) (a K r y : Nat) :=
  (u.down = D ∧ (y = a → X K r a (a+d) → ¬ X K r (a+d) (x+d) →
    ¬Risk A (x+d+1) r K)) ∨
  (y = a ∧ X K r a (a+d) ∧ X K r (a+d) (x+d) ∧ ¬ u.down K r (a+d) (x+d) ∧
    Risk A (x+d+1) r K)

theorem Scene.erased {P : Scene n b} (u : Peak X (x+d) k q z)
    {p : Peak F x K r y} (h : Slice p X D Y a d)
    (power : Powered F X a d) (e : Erase P.B X D u a K r y)
    (f : F = P.lhs) (s : X = P.rhs) (v : a = P.a) (o : Proper P)
    (t : Secured P.S X (a+1) a d) : P.A.rho = P.B.rho := by
  subst F;subst X;subst a
  have top := o.secure t
  have w : P.a+1+b = x+d+1 := P.lenR.symm.trans h.width
  rcases e with ⟨eq,g⟩|⟨eq,v',r',l',u'⟩
  · symm
    refine exact_projection (u:=u) h power top eq ?_
    rintro rfl c m
    apply o.safe p.root_le
    intro a'
    have z' := (P.right.risk (Nat.lt_succ_of_le p.root_le)).mp a'
    rw [w] at z'
    exact g rfl c m z'
  subst y
  symm
  exact cap_projection h power top u v' r' l' o
    ((P.right.risk (Nat.lt_succ_of_le p.root_le)).mpr (by rwa [w]))

theorem erase_change {p : Peak F x K r y} (h : Slice p X D Y a d)
    (power : Powered F X a d) (u : Peak X (x+d) k q z) (e : Erase A X D u a K r y)
    (o : Ordered A) (s : A.take (x+d+1) = X) (f : Ordered F) (old : Same F X x)
    (adv : Short X x F x x) (t : Secured A X (x+d+1) a d)
    (free : Free A (a+1) (x+d-a)) :
    ∃ S W, Ins S A (a+1) (x+d-a) ∧ Paste S F W (a+1) ∧ Change A W x := by
  have l := h.cut
  have w : x+d+1 ≤ A.n := by have z' := h.width;rw [← s,take_n] at z';omega
  have xs : Same X A (x+d+1) := by rw [← s];exact take_same _ _
  have same := old.trans (xs.restrict (by omega))
  have high := (xs.restrict (by omega : x+1 ≤ x+d+1)).short adv
  obtain ⟨S,i⟩ := free.omit (by omega)
  obtain ⟨W,j'⟩ := Paste.build ((same.restrict l).trans i.same) (by rw [h.left];omega) i.size
  have ordered := j'.project i l o f h.left same high (.inl (by omega))
  obtain ⟨v,v'⟩ := j'.advance same high h.left
  refine ⟨S,W,i,j',ordered,v,v',?_⟩
  let P : Scene (F.n-(a+1)) (x+d-a) := ⟨S,W,A,a,j'.ins,i⟩
  have eq : a+1+(x+d-a) = x+d+1 := by omega
  have p' : X = P.rhs := by change X = A.take (a+1+(x+d-a));rw [eq,s]
  rw [← eq] at t
  exact Scene.erased (P:=P) u h power e j'.prefix.symm p' rfl ⟨ordered,o⟩ (t.omit i)

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.erase_change
