import EarlyRoot

/-! # A fixed mark at the last projected column -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

variable {w : Gate A} {plan : Plan w}
namespace Assembly
variable (h : Assembly plan S F B c)
include h

theorem no_split_at_end (m : Mark A d i J r) (v : A k d d i)
    (l : i ≤ w.a) (ri : plan.r = i) (ki : plan.K = k)
    (s : i = w.a → ∃ K q, A K q w.a w.anchor ∧ (k < K ∨ k = K ∧ i < q))
    (b : TallAt A i k i w.last) (z : EndAt B i k i w.x) :
    c = w.a ∧ Ins S A (w.a+1) (plan.cutAt-(w.a+1)) := by
  rcases h.shape with ⟨g,_,_,y⟩|⟨H,g,x,p',_,u,f⟩
  · exact ⟨g,y⟩
  apply False.elim
  rcases Nat.lt_trichotomy i c with e|e|e
  · have y := z.1.earlier h.valid e (Nat.le_of_lt h.base)
    exact z.2 ⟨_,h.width.1,y.trans (.inr (h.split_edge u).1.path)⟩
  · subst c
    have y := p'.higher m
    have := m.at_renew v
    exact z.2 ⟨_,h.width.1,_,_,_,(h.split_edge u).2.bit,by omega,.inl rfl⟩
  have g' : plan.Space c := by
    unfold Plan.Space
    rw [ri,ki]
    exact ⟨e,l,risk_tall.mpr ⟨_,Nat.le_refl _,b⟩⟩
  have extra := (f.resolve_left (fun p => p.1 g')).2
  have u' : w.x+1 < F.n := by rw [extra.len',plan.slice.left];omega
  apply z.2
  refine ⟨_,Nat.le_refl _,?_⟩
  rcases Nat.eq_or_lt_of_le l with e'|e'
  · obtain ⟨_,_,w0,g⟩ := s e'
    rw [e'] at g ⊢
    exact ⟨_,_,_,(h.spacer u').mpr ⟨Nat.le_refl _,w0,w0⟩,g,.inl rfl⟩
  exact (z.1.earlier h.valid e' (Nat.le_of_lt w.cut)).trans (.inr (h.spacer_child u').path)

theorem cleared (u : Ins S A (w.a+1) (plan.cutAt-(w.a+1))) (e : c = w.a)
    (l : i ≤ w.a) (z : EndAt B i k i w.x) : ¬Tall A plan.cutAt i k i := by
  rintro ⟨t,s,g'⟩
  subst c
  have p := plan.first
  let L := plan.cutAt-(w.a+1)
  have v : w.a+1 ≤ t-L := by unfold L;omega
  have y := u.tall_at (i:=i) (K:=k) (r:=i) (t:=t-L)
  rw [push_left _ (Nat.lt_succ_of_le l),push_right _ v,show t-L+L = t by unfold L;omega] at y
  have f := h.paste.ins.tall_at.mpr (y.mp g')
  rw [push_left _ (Nat.lt_succ_of_le l),push_right _ v] at f
  exact z.2 ⟨_,by have := h.width.1;have := h.paste.len;omega,f⟩

theorem shield_end (v : Shortest A w.a w.m w.last)
    (m : Mark A d i J r) (l : i ≤ w.a) (b : A k d d i)
    (z : EndAt B i k i w.x) (t : Top B w.x k i) : Passed B i k i w.x := by
  obtain ⟨_,q⟩ := t
  obtain ⟨e1,e2,_⟩ := q.unique (h.segment v).peak
  subst k;subst i
  by_cases u : plan.r = w.a ∧ Edge A w.a w.anchor plan.K w.a
  · rw [u.1]
    exact (plan.pass_at v u.2).change h.block
  have h' : plan.r = w.a → ∃ K q, A K q w.a w.anchor ∧
      (plan.K < K ∨ plan.K = K ∧ plan.r < q) := by
    intro e
    by_contra g
    apply u
    refine ⟨e,?_,?_⟩
    · have m' : Mark A d w.a J r := e ▸ m
      exact m'.controller_bit plan.active (by rwa [← e])
    intro k q w'
    by_cases v : plan.K < k ∨ plan.K = k ∧ plan.r < q
    · exact False.elim (g ⟨k,q,w',v⟩)
    omega
  have high : TallAt A plan.r plan.K plan.r w.last := by
    rcases Nat.eq_or_lt_of_le l with e|e
    · obtain ⟨_,_,g,y⟩ := h' e
      rw [e] at y ⊢
      exact ⟨_,_,_,g,y,.inr (w.final plan.active)⟩
    have a := (h.valid.interval z.1.path e (Nat.le_of_lt w.cut)).change h.pre.symm w.cut
    have f := m.grows.tall w.valid a ((w.pressing plan.active).live w.valid)
    exact (f.lower_key (m.at_renew b)).trans (.inr plan.throughX)
  obtain ⟨ce,p⟩ := h.no_split_at_end m b l rfl rfl h' high z
  have clear := h.cleared p ce l z
  have keep : ¬plan.Keep := by
    intro g
    have y : plan.cutAt = plan.b := if_pos g
    exact clear ⟨_,by rw [y];exact Nat.le_of_lt plan.hit.lt,high⟩
  have cut : plan.cutAt = w.last+1 := if_neg keep
  rw [cut] at clear
  have seam : ¬plan.Seam := fun t => keep (.inr ⟨t,fun s => clear (risk_tall.mp s.2)⟩)
  exact False.elim (m.off w l (Nat.le_refl _) plan.active b ⟨high,clear⟩
    (plan.top_at_mark m l b seam))
end Assembly

end OneY.Normalization.Table
