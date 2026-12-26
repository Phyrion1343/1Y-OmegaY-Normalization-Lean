import ExtraRows

/-! # The square of a prefix change and a lowered slide -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {x y z K r L s a d k q i : Nat} {f : Stretch}

local notation "H" => Stretch.shift a d
local notation "J" => Stretch.shift (f a) d

/-- The stopping conditions in the two orders of composition coincide. -/
theorem admit_square (c : Packed X Y f (x+d)) (r : Slide B Y (f a) d (f x))
    (l : f.Linear a) (ax : a < x) (e : (J).dn i < f x) (w : q ≤ i) :
    (Admit Y f k q i ∧ Admit X (H) k (f.dn q) (f.dn i)) ↔
    (Admit Y (J) k q i ∧ Admit B f k ((J).dn q) ((J).dn i)) := by
  have u : f.dn ((J).dn i) < x := l.thin ax e
  have t : (H).dn (f.dn i) < x := by
    change pull a d (f.dn i) < x; rw [commute_dn l]; exact u
  have m : (H).up x = x+d := push_right _ (Nat.le_of_lt ax)
  have g : (H).up ((H).dn (f.dn i)) < x+d := m ▸ (H).strict t
  rw [← c.admit_comp g ((H).dn_mono (f.dn_mono w)),
    ← r.admit_comp (f.strict u) (f.dn_mono ((J).dn_mono w)),commute l]

/-- Right of the active root a downward step introduces at most the
explicit extra-row term. -/
theorem square_right (p : Peak A x K r y) (u : Peak X (x+d) L s z)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (ax : a < x)
    (p' : Peak B (f x) K (f r) (f y)) (u' : Peak Y (f (x+d)) L (f s) (f z))
    (t : Slide p.down u.down a d (x+1)) (h : Slide B Y (f a) d (f x))
    (pair : PairRows B Y f a d K r y L s z)
    (v : f z ≤ i) (j : f y ≤ (J).dn i) (e : (J).dn i < f x) (w : q ≤ i) :
    u'.down k q i (f (x+d)) ↔
      Admit Y (J) k q i ∧ p'.down k ((J).dn q) ((J).dn i) (f x) := by
  have u₀ : f.dn ((J).dn i) < x := l.thin ax e
  have d₀ : (H).dn (f.dn i) < x := by
    change pull a d (f.dn i) < x; rw [commute_dn l]; exact u₀
  have t₀ : (H).up ((H).dn (f.dn i)) < x+d :=
    Nat.lt_of_lt_of_eq ((H).strict d₀) (push_right _ (Nat.le_of_lt ax))
  have f₀ : (H).up ((H).dn (f.dn q)) < x+d :=
    Nat.lt_of_le_of_lt ((H).mono ((H).dn_mono (f.dn_mono w))) t₀
  have h₁ : (H).dn (f.dn i) = f.dn ((J).dn i) := commute_dn l _ _
  have h₂ : (H).dn (f.dn q) = f.dn ((J).dn q) := commute_dn l _ _
  have h₃ : Extra Y f L s z k q i ↔ Admit Y (J) k q i ∧
      Extra B f K r y k ((J).dn q) ((J).dn i) := pair.extra l pre v
  have g : x+d ≤ X.n := Nat.le_of_lt (bound u.bit)
  have tp := t (k:=k) (q:=f.dn q) (Nat.lt_succ_self _) d₀
  rw [show (H).up x = x+d from push_right _ (Nat.le_of_lt ax)] at tp
  rw [c.after_peak (by omega : a+1 ≤ x+d) u u' v,b.after_peak ax p p' j,
    and_or_left,h₃,tp,admit_same u.down_same t₀ f₀,
    h₁,h₂,← and_assoc,admit_square (c.packed.restrict g) h l ax e w,and_assoc]

theorem square_gap (p : Peak A x K r a) (u : Peak X (x+d) L s (a+d))
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (ax : a < x)
    (p' : Peak B (f x) K (f r) (f a))
    (t : Slide p.down u.down a d (x+1)) (dp : 0 < d)
    (lo : f a ≤ i) (hi : i < f a+d) (w : q ≤ i)
    (e : Y k q i (f (a+d))) : p'.down k ((J).dn q) (f a) (f x) := by
  have l₀ : a ≤ f.dn i := f.reflects (Nat.le_trans lo (f.infl _))
  have u₀ : f.dn i < a+d := l.thin (by omega : a < a+d)
    (by rwa [add_on l (Nat.le_refl _)])
  obtain ⟨u',v⟩ := (c.rel (by omega : a+1 ≤ a+d)).mp e
  have z := shift_middle (k:=k) (q:=f.dn q) t (Nat.lt_succ_self x) ax l₀ u₀
  rw [push_right _ (Nat.le_of_lt ax)] at z
  have z' := (z.mp ((u.left_iff u₀).mpr v)).2
  rw [commute_dn l] at z'
  rw [b.after_peak ax p p' (Nat.le_refl _)]
  left
  refine ⟨⟨?_,stop_right _ _ _ _ _⟩,by rw [f.project];exact z'⟩
  change Stop B f k (pull (f a) d q) (pull (f a) d q)
  rcases Nat.lt_or_ge q (f a) with g|g
  · rw [pull_left _ (Nat.le_of_lt g)]
    have t' := f.adj.mpr (Nat.le_of_lt g)
    unfold Stop; rw [← pre (Nat.lt_succ_of_le (f.mono t'))]
    exact u'.1
  · rw [pull_gap g (by omega)]
    exact stop_right _ _ _ _ _

theorem square_end (p : Peak A x K r y) (u : Peak X (x+d) L s z)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (ax : a < x)
    (p' : Peak B (f x) K (f r) (f y)) (u' : Peak Y (f (x+d)) L (f s) (f z))
    (t : Slide p.down u.down a d (x+1)) (h : Slide B Y (f a) d (f x))
    (pair : PairRows B Y f a d K r y L s z)
    (loc : z = push a d y ∨ (y = a ∧ z = a)) (dp : 0 < d)
    (e : (J).dn i < f x) (w : q ≤ i) :
    u'.down k q i (f (x+d)) ↔
      Admit Y (J) k q i ∧ p'.down k ((J).dn q) ((J).dn i) (f x) := by
  rcases Nat.lt_or_ge i (f z) with hi|hi
  case inr =>
    apply square_right p u b c l pre ax p' u' t h pair hi _ e w
    rcases loc with g|⟨g,j⟩
    · rw [g,commute_up l] at hi
      exact Nat.le_trans (Nat.le_of_eq ((J).project (f y)).symm) ((J).dn_mono hi)
    · rw [g]; rw [j] at hi; exact pull_after hi _
  rw [u'.left_iff hi]
  rcases loc with g|⟨g,j⟩
  · have fz : f z = (J).up (f y) := by rw [g]; exact commute_up l _ _
    rw [fz] at hi ⊢
    rcases Nat.eq_or_lt_of_le ((J).adj.mpr (Nat.le_of_lt hi)) with eq|lt'
    · have ya : y = a := by
        rcases Nat.lt_trichotomy y a with v|v|v
        · have t : i < f y := Nat.lt_of_lt_of_eq hi (push_left _ (f.strict v))
          have t' : (J).dn i = i := pull_left _ (Nat.le_of_lt (Nat.lt_trans t (f.strict v)))
          omega
        · exact v
        · exact False.elim (Nat.ne_of_lt (Stretch.shift_thin (f.strict v) d hi) eq)
      subst y
      rw [push_base] at g
      subst z
      have up : (J).up (f a) = f a+d := push_base _ _
      have lo : f a ≤ i := Nat.le_of_not_gt (fun t =>
        Nat.ne_of_lt (show (J).dn i < f a by
          change pull (f a) d i < f a
          rw [pull_left _ (Nat.le_of_lt t)]; exact t) eq)
      constructor
      · intro z'
        refine ⟨⟨h.root_stop (root z') (f.strict ax),.inr (by rw [eq]; exact z')⟩,?_⟩
        rw [eq]
        exact square_gap p u b c l pre ax p' t dp lo (by omega) w (by rwa [fz])
      · rintro ⟨⟨_,r'⟩,_⟩
        unfold Stop at r'
        rw [eq] at r'
        exact r'.resolve_left (Nat.ne_of_lt hi)
    · rw [h (f.strict p.left) lt',p'.left_iff lt']
  · subst y; subst z
    have ql := Nat.lt_of_le_of_lt w hi
    have t₁ : (J).dn i = i := pull_left _ (Nat.le_of_lt hi)
    have t₂ : (J).dn q = q := pull_left _ (Nat.le_of_lt ql)
    have ok : Admit Y (J) k q i :=
      ⟨stop_outside _ _ _ (.inl ql),stop_outside _ _ _ (.inl hi)⟩
    rw [t₁,t₂,and_iff_right ok,p'.left_iff hi]
    exact pre (Nat.lt_succ_self _)

/-- Lowered-slide equations survive a background change. -/
theorem square_down (p : Peak A x K r y) (u : Peak X (x+d) L s z)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (ax : a < x)
    (t : Slide p.down u.down a d (x+1))
    (pair : PairRows B Y f a d K r y L s z)
    (loc : z = push a d y ∨ (y = a ∧ z = a)) (dp : 0 < d)
    (gap : Within X B f a d) (orig : Same X A (a+1)) :
    Slide (b.peak ax p).down (c.peak (by omega : a+1 ≤ x+d) u).down (f a) d (f x+1) := by
  have tx : Slide A X a d x :=
    Packed.same ((t.restrict (Nat.le_succ x)).congr p.down_same) u.down_same (by
      intro j v
      change push a d j < x+d
      unfold push; split <;> omega)
  have h := Rebase.transport_slide tx b c l pre gap dp ax (Nat.le_of_lt (bound p.bit))
    (Nat.le_of_lt (bound u.bit)) orig
  have a' := b.peak ax p
  have u' := c.peak (by omega : a+1 ≤ x+d) u
  have x' : (J).up (f x) = f (x+d) :=
    (push_right _ (f.mono (Nat.le_of_lt ax))).trans (add_on l (Nat.le_of_lt ax) _).symm
  intro k q i j e li
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with g|g
  · subst j
    rw [x']
    by_cases qi : q ≤ i
    · rw [admit_same u'.down_same (Nat.lt_of_lt_of_eq ((J).strict li) x')
        (Nat.lt_of_le_of_lt ((J).mono ((J).dn_mono qi)) (Nat.lt_of_lt_of_eq ((J).strict li) x'))]
      exact square_end p u b c l pre ax a' u' t h pair loc dp li qi
    · exact iff_of_false (fun e => qi (le e)) (fun e => qi (widened_le e))
  · exact ((h.congr a'.down_same.symm).same u'.down_same.symm
      (fun _ v => Nat.lt_of_lt_of_eq ((J).strict v) x')) g li

end OneY.Normalization.Table
