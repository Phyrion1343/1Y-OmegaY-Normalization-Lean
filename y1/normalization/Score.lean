import Bar

/-! # The children of each admitted interval have strictly larger grades -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {h h' : Bar}

theorem Chart.lower_root (v' : Chart A o n M) (f : (Bar.row K q).valid A o n i)
    (l : Live A i) (u : q < i) : o q < o i := by
  have b := f.1.resolve_left (Nat.ne_of_lt u)
  have z := v'.tags.along v'.ord (.inr (touch b)) l
  refine Nat.lt_of_le_of_ne z ?_
  intro e
  obtain ⟨d,J,r,y,g,m⟩ := v'.tags.reach_row v'.ord l b e
  have t := f.2
  rw [g.bill y] at t
  rcases g.level m with j|⟨rfl,rfl⟩
  · exact Nat.lt_asymm t (price.up (v'.tags ((touch b).live v'.ord)).bound j)
  unfold price at t;omega

theorem Span.rate_bound (f : Span A o n i h t) (v' : Chart A o n M) :
    h.rate A o n i < stride n M := by
  cases h with
  | base => exact v'.fee_bound (f.path.live v'.ord)
  | row K r =>
    obtain ⟨j,b,_⟩ := f.under
    exact v'.bit_bound (b.row f.valid.1)

theorem Span.limit (f : Span A o n i h t) (v' : Chart A o n M) :
    h.grade A o n M i < n * stride n M :=
  v'.total (f.path.live v'.ord) (f.rate_bound v')

theorem Span.child_up (f : Span A o n i h t) (v' : Chart A o n M)
    (a : Child A i j) (u : j ≤ t) (l : Live A j) :
    h.grade A o n M i < treeGrade A o n M j := by
  cases h with
  | base => exact v'.up a l
  | row K q =>
    have m := a.path.live v'.ord
    have g := (v'.tags l).above a
    rcases Nat.eq_or_lt_of_le g.1 with e|e
    case inr => exact grade.up e (f.rate_bound v')
    obtain ⟨J,r,z⟩ := g.2 e
    have b := z.label.strong (f.under.at_child v'.ord a u)
    change K < J ∨ K = J ∧ (q < r ∨ q = r ∧ HighAt A q K i) at b
    have g : RowAt A i K q := f.valid.1
    unfold treeGrade;rw [z.bill e]
    apply grade.lt (Nat.le_of_eq e)
    change price o n K q < _
    rcases b with b|⟨rfl,b|⟨rfl,p⟩⟩
    · exact price.up (v'.tags (g.live v'.ord m)).bound b
    · have w := at_row z.label.bit
      have y := v'.tags.along v'.ord (g.path.earlier w.path (Nat.le_of_lt b)) (w.live v'.ord m)
      have a' : o q ≠ o r := by
        intro same
        have s := (v'.tags.unequal v'.ord m g w b z.quiet same).1
        exact Nat.ne_of_lt (v'.lower_root f.valid m (Nat.lt_of_lt_of_le b w.le)) (by rwa [s] at same)
      unfold price;omega
    exact False.elim (z.quiet p)


def Bar.allowed (h : Bar) (A : Table) (i : Nat) :=
  match h with
  | .base => True
  | .row k q => RowAt A i k q

theorem Bar.allowed_of_valid (v : h.valid A o n i) : h.allowed A i := by
  cases h with
  | base => trivial
  | row => exact v.1

theorem SelectedAt.restore (b : SelectedAt A i h t) (g : h.allowed A i) (o : Nat → Nat) (n : Nat) :
    ∃ h', Span A o n i h' t ∧ h.rate A o n i ≤ h'.rate A o n i ∧
      (Clean A i h' t → Clean A i h t) := by
  by_cases z : h.valid A o n i
  · exact ⟨h,⟨z,b⟩,Nat.le_refl _,fun e => e⟩
  cases h with
  | base => exact False.elim (z trivial)
  | row k q =>
    have v : RowAt A i k q := g
    exact ⟨.base,.tree b.path,Nat.le_of_not_lt (fun y => z ⟨v,y⟩),fun c => c.base⟩

theorem Span.score (h : Bar) (l : h.valid A o n i) :
    fee A o n i ≤ h.rate A o n i := by
  cases h with
  | base => exact Nat.le_refl _
  | row => exact Nat.le_of_lt l.2

end OneY.Normalization.Table
