import LocalReach
import Gate

/-! # Turning an overshoot into a specific projected prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

theorem Slide.period_same (v : Slide A A a d j) (w : Slide B B a d j)
    (p : Same A B (a+d+1)) (l : a < j) (z : 0 < d) : Same A B (j+d) := by
  induction l with
  | refl => rwa [show a+1+d = a+d+1 by omega]
  | @step j h ih =>
    have u := ih (v.restrict (Nat.le_succ _)) (w.restrict (Nat.le_succ _))
    rw [show j+1+d = j+d+1 by omega]
    exact slide_same (v.congr (u.restrict (by omega))) w h p

theorem Excess.stream (h : Excess A a m t) (l : Slide Z Z a (m-a) (t-(m-a)+1))
    (s : Same Z A (m+1)) :
    Same Z A t ∧ Short Z t A t t := by
  obtain ⟨d,j,rfl,rfl,h⟩ := h
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel] at l
  have z := h.width
  have prior := Slide.period_same (l.restrict (Nat.le_succ _)) h.prior s h.start z
  obtain ⟨B,v,w,b⟩ := h.failed
  have pre := s.trans (w.symm.restrict (Nat.add_lt_add_right h.start _))
  have sm := slide_same (l.congr (prior.restrict (by omega))) v h.start pre
  exact ⟨prior,sm.symm.short b⟩

theorem offset_exists (l : a < m) (w : m < t) :
    ∃ x n, a < x ∧ x ≤ m ∧ x+(n+1)*(m-a) = t := by
  let d := m-a
  have v : 0 < d := Nat.sub_pos_of_lt l
  have eq := Nat.mod_add_div (t-(m+1)) d
  have b := Nat.mod_lt (t-(m+1)) v
  refine ⟨a+1+(t-(m+1))%d,(t-(m+1))/d,by omega,by unfold d at *;omega,?_⟩
  rw [Nat.succ_mul,Nat.mul_comm ((t-(m+1))/d)]
  unfold d at *
  omega

theorem Rise.mismatch (p : Rise A G m K q a) (o : Ordered A)
    (h : Excess A a m (x+(n+1)*(m-a))) (l : a < x) (w : x ≤ m) :
    ∃ Z, Mismatch p.peak (A.take (x+(n+1)*(m-a)+1)) Z x n := by
  have left := h.left
  have u := h.bound_end
  have last := h.start
  obtain ⟨Z,v,z⟩ := p.peak.build (n+1)
  have t := v.period left (Nat.succ_pos 0) (Nat.le_refl (n+1))
  rw [Nat.one_mul] at t
  have b : x+(n+1)*(m-a)-(m-a)+1 ≤ border m a n+1 := by
    rw [Nat.succ_mul];unfold border;omega
  obtain ⟨pre,s⟩ := h.stream (t.restrict b) (v.start.trans p.same)
  refine ⟨Z,l,w,Nat.min_eq_left u,p.width,v,pre.trans ((take_same _ _).symm.restrict
    (Nat.le_succ _)),s.change_right (take_same _ _),o.trim _,?_⟩
  rw [z];unfold border;omega

theorem Shortest.gate (h : Shortest A a m t) (o : Ordered A) :
    ∃ u : Gate A, u.a = a ∧ u.m = m ∧ u.last = t := by
  obtain ⟨G,K,q,p⟩ := h.controller o
  obtain ⟨x,n,l,v,e⟩ := offset_exists h.bad.left h.bad.start
  subst t
  obtain ⟨Z,z⟩ := p.mismatch o h.bad l v
  have w := h.bad.start
  have b := h.bad.bound_end
  obtain ⟨F,i,k,r,u⟩ := o.rise (by omega : 0 < x) (by omega)
  have same : (A.take (x+(n+1)*(m-a)+1)).take (x+1) = A.take (x+1) := take_take _ (by omega)
  exact ⟨⟨G,_,Z,K,q,a,m,n,x,p.peak,z,rfl,o,p.ordered,F,i,k,r,u.peak,u.ordered,u.width,
    u.start.trans same.symm,h.reach p l v u⟩,rfl,rfl,rfl⟩

theorem Gate.excess (v : Gate A) : Excess A v.a v.m v.last := by
  let j := v.last-(v.m-v.a)
  have l := v.root.left
  have t := Nat.lt_of_le_of_lt v.border v.axis
  have eq : j+(v.m-v.a) = v.last := by unfold j;omega
  have p := v.clash.tiles.period l (Nat.succ_pos 0) (Nat.le_refl (v.n+1))
  rw [Nat.one_mul] at p
  have w : j ≤ Table.border v.m v.a v.n := by
    have := v.stop
    unfold j Gate.last Gate.d Table.border
    rw [Nat.succ_mul];omega
  have s : Same v.Z A v.last := v.clash.prior.trans
    (v.start.symm.restrict (Nat.le_succ _))
  refine ⟨v.m-v.a,j,by omega,eq,Nat.sub_pos_of_lt l,by omega,
    v.Z,(p.restrict (Nat.succ_le_succ w)).congr (s.restrict (by omega)),?_,?_⟩
  · rwa [eq]
  · rw [eq]
    exact v.clash.lost.change_right v.start

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Shortest.gate
