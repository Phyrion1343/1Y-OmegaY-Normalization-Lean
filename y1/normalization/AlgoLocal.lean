import AlgoCore

/-! # Certificates for the initial controller and a later local controller -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}
variable {R U : Sheet} {protect : Bool}

/-- Any genuine failing controller which is reachable from the
increment of the projected prefix can be processed. -/
theorem local_gate (v : Blocks A a m t) (o : Ordered A)
    (reach : ∀ {G W : Table} {K r i q b x : Nat},
      Rise A G m K r a → a < x → x ≤ m → t - offset a m t = x →
      Rise A W x i q b → Comes G W) :
    ∃ u : Gate A, u.m = m ∧ u.last = t := by
  obtain ⟨e,G,K,r,p⟩ := v
  obtain ⟨x,n,l,f,rfl⟩ := offset_exists e.left e.start
  obtain ⟨Z,z⟩ := p.mismatch o e l f
  have s := e.start
  have j := e.bound_end
  obtain ⟨W,i,q,b,g⟩ := o.rise (by omega : 0 < x) (by omega)
  have h : (A.take (x+(n+1)*(m-a)+1)).take (x+1) = A.take (x+1) := take_take _ (by omega)
  have y := reach p l f (by rw [offset_eq l f,Nat.add_sub_cancel]) g
  exact ⟨⟨G,_,Z,K,r,a,m,n,x,p.peak,z,rfl,o,p.ordered,W,i,q,b,g.peak,g.ordered,g.width,
    g.start.trans h.symm,y⟩,rfl,rfl⟩

theorem cursor_generator (u : Shows A M A.n) (o : Ordered A)
    (h : locate M A.n = some (m,t)) : ∃ T k q a, Rise A T m k q a ∧ Standard T := by
  unfold locate at h
  split at h
  · contradiction
  rename_i l
  obtain ⟨G,K,r,a,v⟩ := o.rise (Nat.succ_pos 0) (by omega)
  obtain ⟨Z,s⟩ := periodic v
  have w := cursor_ok u o s (Nat.lt_succ_self _) s.start.symm
    (by omega : 2 + (A.n-2) = A.n)
  have y := Standard.short v.ordered (Nat.le_of_eq v.width)
  rw [h] at w
  obtain ⟨T,k,q,b,g,e⟩ := w.2.2
  exact ⟨_,_,_,_,g,y.comes e⟩

theorem initial_gate (u : Shows A M A.n) (o : Ordered A)
    (h : locate M A.n = some (m,t)) : ∃ v : Gate A, v.m = m ∧ v.last = t := by
  obtain ⟨b,t',_⟩ := locate_some u o h
  obtain ⟨T,k,q,a,g,z⟩ := cursor_generator u o h
  apply local_gate ((accepts_iff u o t').mp b) o
  intro G W K r i q' b' x p l f _ w
  rcases Nat.eq_or_lt_of_le f with rfl|e
  · exact .inl (p.unique w)
  have t : Standard G := by rw [p.unique g];exact z
  exact t.regular.reached p.ordered (w.change (p.pre.restrict e)
    (by rw [p.width];omega))

def headUp (M : Mat) (m : Nat) := prefixCol M m (raisedCol M m)

theorem raised_ok (u : Shows A M A.n) (p : Rise A G m K r a) :
    Records G (headUp M m) := by
  refine ⟨p.width.symm,?_⟩
  rw [p.width]
  exact (u.change p.pre p.bound_col.le).set (controller u p.bound_col p).1

def relative (M : Mat) (m x : Nat) : Bool :=
  if x = m then true else (cursor (headUp M m).cols (m-x) (x+1) x).isNone

theorem relative_ok (u : Shows A M A.n) (p : Rise A G m K r a) (l : x ≤ m)
    (w : Rise A W x J q b) (e : relative M m x = true) : Comes G W := by
  rcases Nat.eq_or_lt_of_le l with rfl|z
  · exact .inl (p.unique w)
  have g := w.change (p.pre.restrict z) (by rw [p.width];omega)
  obtain ⟨Z,c⟩ := periodic g
  have r' := cursor_ok (raised_ok u p).shows p.ordered c (Nat.lt_succ_self _) c.start.symm
    (by rw [p.width];omega : x+1 + (m-x) = G.n)
  rw [relative,if_neg (Nat.ne_of_lt z),Option.isNone_iff_eq_none] at e
  rw [e] at r'
  exact r'

theorem later_gate (u : Shows A M A.n) (o : Ordered A)
    (h : accepts M m t) (v : t < A.n)
    (e : relative M m (t-offset (anchor M m) m t) = true) :
    ∃ w : Gate A, w.m = m ∧ w.last = t := by
  apply local_gate ((accepts_iff u o v).mp h) o
  intro G W K r i q b x p _ l f w
  rw [f] at e
  exact relative_ok u p l w e

end OneY.Normalization.Machine
