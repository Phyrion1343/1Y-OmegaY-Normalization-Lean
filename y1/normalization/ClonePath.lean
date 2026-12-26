import Joint

/-! # A direct high child controls a split or gives a virtual copy -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

theorem TallAt.copy_cut (h : TallAt F a H g x) (o : Ordered F) (p : Peak F x K r y) :
    (∃ b k q, p.down k q a b ∧ (H < k ∨ H = k ∧ g < q) ∧
      (Touch F b x ∨ (b = x ∧ Touch p.down y x))) ∨
    (y = a ∧ (H < K ∨ H = K ∧ g < r)) := by
  obtain ⟨b,k,q,c,t,z,w⟩ := h.direct o
  rcases t with e|e
  · subst b
    by_cases u : p.down k q a x
    · have l : y ≤ a := Nat.le_of_not_lt fun r' => c.last r' (touch p.bit)
      exact .inl ⟨x,_,_,u,w,.inr ⟨rfl,p.lower_touch l (touch u)⟩⟩
    obtain ⟨rfl,rfl,rfl⟩ := Slice.lost p z u
    exact .inr ⟨rfl,w⟩
  exact .inl ⟨_,_,_,(p.down_same e.lt).mpr z,w,.inl e⟩

namespace Slice
variable {p : Peak F x K r y}

theorem clone_earlier (h : Slice p T D Y a 1) (l : i < a) :
    T k q i (a+1) ↔ T k q i a :=
  (shift_anchor h.slide h.cut l).trans (h.pre (Nat.lt_succ_self _)).symm

theorem clone_bound (h : Slice p T D Y a 1) (c : Clone F Y a H g)
    (s : H < k ∨ H = k ∧ g < q) : ¬T k q a (a+1) := by
  intro v
  have u := c.cap ((h.end' (Nat.succ_lt_succ h.cut)).mp v)
  omega

theorem clone_power (h : Slice p T D Y a 1) (c : Clone F Y a H g)
    (u : TallAt F a H g x) (o : Ordered F) :
    Controlled F T a 1 ∨ (y = a ∧ ¬ T K r a (a+1) ∧ Slide F T a 1 F.n) := by
  rcases u.copy_cut o p with ⟨b,k,q,w,g',z⟩|⟨e,e'⟩
  · exact .inl (split_control p h.left h.pre.symm (fun l => h.clone_earlier l)
      (by rw [h.width];have := h.cut;omega) w (h.clone_bound c g') z)
  have m := h.clone_bound c e'
  subst y
  have t := (h.hit fun _ => m).resolve_right (by rintro ⟨rfl,v,_⟩;exact m v)
  exact .inr ⟨rfl,m,by rw [h.left];exact h.exact_hit t⟩

theorem clone_path (h : Slice p T D Y a 1) (c : Clone F Y a H g)
    (u : TallAt F a H g x) (o : Ordered F) : Touch T (a+1) (x+1) := by
  by_cases z : Touch p.down a x
  · obtain ⟨k₀,q₀,w₀⟩ := z
    have t := touch ((shift_image h.floor (Nat.lt_succ_self _)).mpr w₀)
    rw [push_base,push_right _ (Nat.le_of_lt h.cut)] at t
    obtain ⟨j,l,e⟩ := h.above.promote h.start t
    rcases Nat.eq_or_lt_of_le l with f|f
    · rwa [f]
    have b := e.lt
    obtain ⟨k,q,w⟩ := o.interval u.path (by omega : a < j-1) (by omega)
    have v := (shift_image h.slide (show j-1 < x by omega)).mpr w
    rw [push_base,push_right _ (by omega : a ≤ j-1),Nat.sub_add_cancel (by omega)] at v
    exact (touch v).trans e
  have eq : y = a := Classical.byContradiction fun r' => z (p.survives u.path (Ne.symm r'))
  subst y
  obtain ⟨b,k,q,l,i',j',g'⟩ := u.direct o
  rcases i' with e|e
  · subst b
    obtain ⟨rfl,rfl,_⟩ := lost p j' (fun v => z (touch v))
    have low := h.clone_bound c g'
    obtain t|⟨rfl,w,_⟩ := h.hit (fun _ => low)
    · rw [push_base] at t; exact touch t
    exact False.elim (low w)
  exact False.elim (z (p.lower_touch (Nat.le_of_lt l.path.lt)
    (p.survives e (Nat.ne_of_gt l.path.lt))))

end Slice

end OneY.Normalization.Table
