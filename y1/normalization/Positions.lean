import Over

/-! # Three positions for the start of a failing return -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch}

theorem shift_pair (lr : r ≤ a) (w : a ≤ r+e) (L : Nat) :
    (Stretch.shift a L).comp (Stretch.shift r e) = Stretch.shift r (e+L) := by
  apply Stretch.ext_up
  intro i
  change push a L (push r e i) = push r (e+L) i
  unfold push;repeat' split
  all_goals omega

namespace Over

theorem earlier (h : Over A r (e+L) j) (l : r ≤ a) (w : a ≤ r+e) (v : 0 < e)
    (s : Slide A A a L (j+e+1)) : Over A r e j := by
  obtain ⟨B,p,m,b⟩ := h.failed
  rw [← Nat.add_assoc] at m b
  exact pull h.start v (by have := h.start;omega) s
    (by rw [shift_pair l w];exact p) m b

theorem later (h : Over A (r+L) d (j+L)) (l : a ≤ r)
    (s : Slide A A a L (j+d+1)) : Over A r d j := by
  obtain ⟨B,p,m,b⟩ := h.failed
  rw [show j+L+d = j+d+L by omega] at m b
  have rj : r < j := by have := h.start;omega
  refine pull rj h.width (by omega) s ?_ m b
  have eq := commute ((Stretch.linear_shift a L).sub l) d
  rw [show (Stretch.shift a L).up r = r+L from push_right _ l] at eq
  rw [eq]
  apply Packed.comp (s.restrict (by omega : j+1 ≤ j+d+1)) p
  intro i t
  change push a L i < _
  unfold push;split <;> omega

theorem impossible (h : Over A a L j) (s : Slide A A a L (j+1)) : False := by
  obtain ⟨B,t,v,i,k,q,_,b,c,_⟩ := h.failed
  have r := slide_same t s h.start (v.restrict (by have := h.start;omega))
  exact c ((r (Nat.lt_succ_self _)).mpr b)

end Over

theorem Slide.across (s : Slide A A a L (b+1)) (u : a ≤ i) (v : i < a+L)
    (l : a ≤ r) (w : r ≤ b) (h : A k q i (r+L)) : A k q i (a+L) := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · rwa [e]
  let f := Stretch.shift a L
  have z : f.dn i = a := by
    change pull _ _ _ = _
    unfold pull;split <;> omega
  have y : A k q i (f r) := by rw [show f r = r+L from push_right _ l];exact h
  have o : Stop A f k q i := ((s (Nat.lt_succ_of_le w) (by rw [z];exact e)).mp y).1.2
  unfold Stop at o
  rw [z,show f a = a+L from push_base _ _] at o
  exact o.resolve_left (Nat.ne_of_lt v)

theorem Peak.no_cross (p : Peak F (a+L) K k a) (o : Ordered F)
    (w : Same A p.down (a+L+1))
    (l : a < r) (v : r < a+L)
    (s : ∀ {i k q}, a ≤ i → i < r → A k q i r → A k q i (a+L)) : False := by
  have same := (w.restrict (Nat.le_succ _)).trans p.down_same
  have z : ∀ {i k q}, a ≤ i → i < r → F k q i r → p.down k q i (a+L) :=
    fun i j b => (w (Nat.lt_succ_self _)).mp (s i j ((same v).mpr b))
  have m : ¬F K k a r := fun t =>
    ((p.right_iff (Nat.le_refl _)).mp (z (Nat.le_refl _) l t)).2 ⟨rfl,rfl,rfl⟩
  obtain ⟨b,u,v,y,c,t,e⟩ := o v l p.bit m
  exact e ((p.right_iff (Nat.le_of_lt y)).mp (z (Nat.le_of_lt y) c t)).1

theorem Over.middle (h : Over A r d j) (p : Peak F (a+L) K k a)
    (o : Ordered F) (pre : Same A p.down (a+L+1))
    (l : a < r) (v : r < a+L) (m : a+L ≤ r+d)
    (s : Slide A A a L (j+d-L+1)) : False := by
  have t := h.start
  apply p.no_cross o pre l v
  intro i k q e w b
  have z := (shift_anchor h.prior t w).mpr b
  exact s.across e (Nat.lt_trans w v) (by omega : a ≤ r+d-L) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : L ≤ r+d)])

end OneY.Normalization.Table
