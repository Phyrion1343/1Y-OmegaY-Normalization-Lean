import PayEarly

/-! # Independent deletion and the unedited part of every projection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {w : Gate A} {plan : Plan w} {h : Bar}

/-- A threshold to the left of the deleted block has no moving root. -/
theorem Bar.left_map (u : h.allowed B i) (l : i < a) :
    h.map (push a d) = h := by
  cases h with
  | base => rfl
  | row K r =>
    have z := Nat.lt_of_le_of_lt (RowAt.le u) l
    simp only [Bar.map,push_left _ z]

theorem Gate.pays_siblings (z : Source A o n M L g)
    (v : Shortest A w.a w.m w.last) (a' : ¬w.Active)
    (s : Ins B A w.a w.d) (m : Chart B (o ∘ push w.a w.d) n M) :
    Account B (o ∘ push w.a w.d) n M L g := by
  have q : ∀ j, o (push w.a w.d j) = (o ∘ push w.a w.d) j := fun _ => rfl
  have t' : Rewrite w true B := .independent a' s
  have y := t'.correct
  intro i
  rcases Nat.lt_or_ge i w.a with l|l
  case inr => exact (s.funded_iff l q).mp (z.account _)
  have u := Nat.lt_trans l w.cut
  have k : ∀ j, j ≤ i → (o ∘ push w.a w.d) j = o j := by
    intro j h;rw [Function.comp_apply,push_left _ (Nat.lt_of_le_of_lt h l)]
  intro h t f e
  rcases Nat.lt_or_ge t w.x with x|x
  · apply w.before_x v y.old z f e x k
    intro j a _ stop p
    have y' := s.paths.mpr p
    rw [push_left _ (Nat.lt_of_le_of_lt a.le l)] at y'
    have b := stop.ends (Nat.le_trans a.le (Nat.le_of_lt f.lt)) z.ord (.inr y')
    unfold push at b;split at b <;>omega
  have r := Nat.le_trans (Nat.le_of_lt w.cut) x
  have b := Bar.allowed_of_valid f.valid
  have p := s.selected_bar.mpr f.under
  rw [push_left _ l,Bar.left_map b l,push_right _ r] at p
  have z' := z.back p (Bar.change_allowed b y.old.symm u)
    (e.trans (z.toChart.pre_grade y.old u (p.path.live z.ord) k b))
  have notclean : ¬Clean A i h (t+w.d) := fun c =>
    c.block w.excess (Nat.le_of_lt l) (Nat.add_le_add_right x _) (fun e => by omega)
  have d' : degree B i t ≤ degree A i (t+w.d) := by
    rw [← push_right w.d r]
    apply degree.map (push w.a w.d)
    · intro j u m
      have h' := s.child.mpr m
      rw [push_left _ l] at h'
      exact ⟨push_mono _ _ u,h'⟩
    exact fun ⦃_ _⦄ _ _ _ _ b => (push_inj _ _).mp b
  exact y.paid m z.toChart u (by omega) x z' notclean p.path f.path
    (by omega) (fun _ => by omega)


theorem Assembly.pays_early (v' : Assembly plan S F B c)
    (z : Source A o n M L g) (v : Shortest A w.a w.m w.last)
    (k : ∀ j, j ≤ w.a → p₀ j = o j) (l : i ≤ w.a)
    (f : Span B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i) (x : t < w.x) :
    Paid B p₀ (n*stride n M) M L i h t := by
  apply w.before_x v v'.pre z f e x (fun j q => k _ (q.trans l))
  intro j r _ b q
  rcases Nat.eq_or_lt_of_le x with h'|h'
  case inr => exact b (q.change v'.pre.symm h')
  have p := f.path.change v'.pre.symm x
  have a := w.cut
  have u : Contains A i w.a := z.ord.between (.inr p) l (by omega)
  change ¬ Touch A j t.succ at b
  rw [h'] at b
  exact b ((r.trans (u.trans (.inr plan.active_path))).to_touch
    (Nat.lt_of_le_of_lt (r.le.trans l) a))

end OneY.Normalization.Table
