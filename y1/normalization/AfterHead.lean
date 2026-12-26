import RearFunds

/-! # Which thresholds can reach the first column after the projection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {w : Gate A} {plan : Plan w} {h : Bar}

theorem Gate.test_if_lower (w : Gate A) (b : h.allowed A w.a)
    (z : h.cut A w.a k q) (m : k < w.H ∨ k = w.H ∧ q ≤ w.g)
    (e : k = w.H → q = w.g → Static A w.a w.H w.g) :
    h.test A w.a w.m := by
  cases h with
  | base => trivial
  | row K r =>
    apply (w.back (Nat.le_refl _)).mp
    apply w.predecessor b
    change K < k ∨ K = k ∧ (r < q ∨ r = q ∧ HighAt A r K w.a) at z
    by_cases v : K = w.H ∧ r = w.g
    · obtain ⟨eq,er⟩ := v;subst K;subst r
      have y := e (by omega) (by omega)
      rcases z with v'|⟨v',v|⟨_,b⟩⟩
      · omega
      · omega
      exact False.elim (y b)
    omega

theorem Plan.test_on_plain (p : Plan w) (v : p.Plain p.cutAt) (l : p.cutAt ≤ t)
    (b : h.allowed A w.a) (f : Strong A w.a h t) : h.test A w.a w.m := by
  obtain ⟨k,q,e,c⟩ := f
  apply w.test_if_lower b c
  · by_contra m
    exact v.1 ⟨t,l,_,_,_,e,by omega,.inl rfl⟩
  intro y z a
  subst k;subst q
  exact v.2.1 ⟨a.above,_,l,a.trans (touch e),e⟩

theorem Plan.Pick.cap_here (u : plan.Pick w.a K r) :
    K < w.H ∨ K = w.H ∧ r ≤ w.g := by
  generalize e : w.a = c at u
  cases u with
  | low h _ => have := (Plan.Extra.low _ h).smaller;omega
  | inherited _ a => have := a.1;omega
  | direct => omega

theorem Gate.strong_anchor (w : Gate A) (p : Plan w) (v : Strong A w.a h w.anchor)
    (b : h.allowed A w.a) :
    SelectedAt A w.a h w.last ∧ h.test A w.a w.m := by
  refine ⟨v.under.along (.inr (w.final p.active)),?_⟩
  obtain ⟨_,_,e,z⟩ := v
  have := w.anchor_bound e
  exact w.test_if_lower b z (by omega) (fun _ _ => by omega)

theorem Plan.strong_at_cut (p : Plan w) (l : p.cutAt ≤ t) (v : Strong A w.a h t) :
    SelectedAt A w.a h w.last := by
  have m := v.under.at_child w.valid p.next (p.b_le.trans l)
  exact m.under.along (.inr p.hit)

theorem Ins.head_strong (z : Ins A B (i+1) x) (u : h.allowed B i)
    (b : Strong B i h (i+1+x)) : Strong A i h (i+1) := by
  have y := z.strong_bar (i:=i) (t:=i+1) (h:=h)
  rw [push_base,push_left _ (Nat.lt_succ_self _),Bar.left_map u (Nat.lt_succ_self _)] at y
  exact y.mp b


theorem Assembly.head_after (a' : Assembly plan S F B c) (f : Span B p₀ n w.a h t)
    (l : w.x < t) : SelectedAt A w.a h w.last ∧ h.test A w.a w.m := by
  have g := w.cut
  have b := Bar.allowed_of_valid f.valid
  have y := Bar.change_allowed b a'.pre.symm g
  have m := f.under.earlier a'.valid (Nat.lt_succ_of_lt g) l
  have u : Child B w.a (w.x+1) :=
    ⟨m.path,fun z r => a'.stops z (Nat.le_of_lt_succ r.lt) r⟩
  have z := m.at_child a'.valid u (Nat.le_refl _)
  rcases Nat.lt_or_ge (w.x+1) F.n with v|v
  · obtain ⟨_,_,e,p⟩ := z
    exact w.strong_anchor plan ⟨_,_,((a'.spacer v).mp e).2.1,
      (h.change_cut a'.pre.symm g).mp p⟩ y
  have len : w.x+1 = F.n := Nat.le_antisymm a'.width.1 v
  have c' : c = w.a := Nat.le_antisymm a'.before
    (Nat.le_of_not_lt (fun g' => a'.free g' (by omega) v u.path))
  subst c
  rw [len,← a'.paste.len] at z
  have p := a'.paste.ins.head_strong b z
  rcases a'.shape with ⟨_,_,d',u'⟩|⟨K,r,j,sel,l',d',_⟩
  · have p' := (u'.strong_bar (i:=w.a) (h:=h) (t:=w.a+1)).mpr p
    rw [push_base,push_left _ (Nat.lt_succ_self _),Bar.left_map y (Nat.lt_succ_self _),
      Nat.add_sub_of_le plan.first] at p'
    exact ⟨plan.strong_at_cut (Nat.le_refl _) p',
      plan.test_on_plain d' (Nat.le_refl _) y p'⟩
  have s := (h.change_cut d'.same.symm (Nat.lt_succ_self _)).mp (d'.self_edge.strong p)
  have e := w.test_if_lower y s sel.cap_here (fun e t => by rw [← e,← t];exact sel.static)
  obtain ⟨b,k,q,v',u',m',t'⟩ := d'.high.1.direct w.valid
  have y' : SelectedAt A w.a h j :=
    ⟨_,⟨_,_,m',Bar.cut_mono s (by omega)⟩,u'⟩
  exact ⟨y'.earlier w.valid (Nat.lt_trans w.cut w.current) (sel.within l' d'),e⟩

end OneY.Normalization.Table
