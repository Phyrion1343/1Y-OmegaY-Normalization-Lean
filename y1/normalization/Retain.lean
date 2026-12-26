import Available

/-! # Keeping the direct child of the controller root -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A F X D Y S Z G W T : Table} {m K r x a d y k q z n b j L g : Nat}

def Protected (A T : Table) (b x a d K r y : Nat) :=
  y = a → T K r a (a+d) → ¬ T K r (a+d) (x+d) → ¬ Risk A b r K

theorem Scene.retained {P : Scene n j} {p : Peak F x K r y}
    (h : Slice p T D Y a d) (o : Proper P)
    (f : F = P.lhs) (s : T = P.rhs) (v : a = P.a)
    (t : Secured P.S T (a+1) a d) (safe : Protected P.S T (a+1) x a d K r y) :
    P.A.rho ≤ P.B.rho := by
  subst F;subst T;subst a
  have top := o.secure t
  rcases h.classify with z'|⟨rfl,w,z'⟩
  · exact covered z' top h.pos
  exact low_covered (h.low w) h.left top (o.safe p.root_le (safe rfl w z'))


theorem retain_change {p : Peak F x K r y} (h : Slice p T D Y a d)
    (o : Ordered A) (t : Available A T b (x+d)) (z : Child A a b)
    (f : Ordered F) (old : Same F A x) (adv : Short A x F x x)
    (top : Secured A T b a d) (safe : Protected A T b x a d K r y)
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
  refine Scene.retained h ⟨by rw [pw];exact ord,ob⟩ fl pt.symm pa.symm ?_ ?_
  · rw [ps]
    exact top.omit i
  rw [ps]
  intro ey e' n'
  have rl := p.root_le
  exact fun risk => safe ey e' n' ((i.risk (by omega : r < a+1)).mp risk)

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.retain_change
