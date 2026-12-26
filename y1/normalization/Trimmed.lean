import SplitStrength

/-! # The precise truncation on the last column of a clone -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem Peak.before (b : Peak A t K r y) (l : i < y) :
    A k q i t ↔ A k q i y ∧ (k < K ∨ k = K ∧ q ≤ r) := by
  constructor
  · intro v
    exact ⟨(branch (b.lower_path v (Nat.le_trans (le v) (Nat.le_of_lt l))) l).mp v,
      by have := b.high v;omega⟩
  rintro ⟨e,g⟩
  exact (branch (RowAt.down (.inr (root e)) b.bit g) l).mpr e

/-- The exact initial part of an image column retained by a split. -/
def Under (k q i K s z : Nat) :=
  k < K ∨ k = K ∧ (q < s ∨ q = s ∧ i ≤ z)

theorem Peak.under (b : Peak A t K s z) (h : A k q i t) : Under k q i K s z := by
  unfold Under;have := b.high h;omega

structure Trimmed (X Y : Table) (t K s z : Nat) : Prop where
  pre : Same X Y t
  top : Peak X t K s z
  iff : ∀ ⦃k q i⦄, X k q i t ↔ Y k q i t ∧ Under k q i K s z

theorem Slice.cap_bound {p : Peak F x K r y} (v : Slice p X Z Y a 1) :
    Peak Y (x+1) K (push a 1 r) (push a 1 y) := by
  have e := v.ceil.peak (Stretch.shift_thin v.cut _) p
  rwa [v.fx] at e

theorem Slice.same_after {p : Peak F x K r y} (v : Slice p X Z Y a 1)
    (l : push a 1 y < i) : X k q i (x+1) ↔ Y k q i (x+1) :=
  (v.right l).symm.trans (v.interval.right l)

theorem Slice.cap_same {p : Peak F x K r y} (v : Slice p X Z Y a 1)
    (b : Peak X (x+1) K s (push a 1 y)) (z : s ≤ push a 1 r) :
    Trimmed X Y (x+1) K s (push a 1 y) := by
  refine ⟨v.end',b,?_⟩
  intro k q i
  have u := v.cap_bound
  rcases Nat.lt_trichotomy i (push a 1 y) with l|l|l
  · have w := u.left
    rw [b.before l,u.before l,v.end' w]
    unfold Under
    constructor
    · rintro ⟨e,g⟩;exact ⟨⟨e,by omega⟩,by omega⟩
    rintro ⟨⟨e,_⟩,g⟩;exact ⟨e,by omega⟩
  · subst i
    constructor
    · exact fun h => ⟨v.upper (Nat.le_refl _) h,b.under h⟩
    rintro ⟨h,g⟩
    unfold Under at g
    exact ((at_row h).change v.end' b.left).down b.bit (by omega)
  have t := v.same_after (k:=k) (q:=q) l
  exact ⟨fun h => ⟨t.mp h,b.under h⟩,fun e => t.mpr e.1⟩

theorem Slice.cap_early {p : Peak F x K r a} (v : Slice p X Z Y a 1)
    (b : Peak X (x+1) K r a) (h : X K r a (a+1)) :
    Trimmed X Y (x+1) K r a := by
  refine ⟨v.end',b,?_⟩
  intro k q i
  have u := v.cap_bound
  rw [push_base] at u
  have l := p.root_le
  have y : Y K r a (x+1) := by
    rw [← show push a 1 x = x+1 from v.fx]
    have h' := (v.end' v.anchor).mp h
    rw [shift_middle v.ceil (Nat.lt_succ_self _) v.cut (Nat.le_refl _) (Nat.lt_succ_self _),
      pull_left _ l]
    exact ⟨h',p.bit⟩
  rcases Nat.lt_trichotomy i a with z|z|z
  · rw [b.before z,u.before (Nat.lt_succ_of_lt z),shift_anchor v.ceil (Nat.lt_succ_of_lt v.cut) z,v.pre (Nat.lt_succ_self _)]
    have g : r ≤ push a 1 r := by unfold push;split <;> omega
    unfold Under
    constructor
    · rintro ⟨e,g⟩;exact ⟨⟨e,by omega⟩,by omega⟩
    rintro ⟨⟨e,_⟩,g⟩;exact ⟨e,by omega⟩
  · subst i
    constructor
    · intro e
      exact ⟨((at_row e).change v.end'.symm b.left).down y (by have := b.high e;omega),
        b.under e⟩
    rintro ⟨e,g⟩
    unfold Under at g
    exact ((at_row e).change v.end' b.left).down b.bit (by omega)
  rcases Nat.eq_or_lt_of_le z with e|e
  · subst i
    constructor
    · exact fun g => ⟨v.upper (by change push a 1 a ≤ a+1;rw [push_base]) g,b.under g⟩
    rintro ⟨m,t⟩
    unfold Under at t
    apply v.lower (by change push a 1 a ≤ a+1;rw [push_base])
    have w : push a 1 x = x+1 := v.fx
    rw [← w] at m ⊢
    have g := v.ceil.under m (Nat.lt_succ_self _) (Stretch.shift_thin v.cut _ (lt m))
    change F k (pull a 1 q) (pull a 1 (a+1)) x at g
    rw [pull_gap (by omega) (Nat.le_refl _)] at g
    have ad := ((v.ceil (Nat.lt_succ_self _) (Stretch.shift_thin v.cut _ (lt m))).mp m).1
    have sy : Same Z Y x.succ := v.start.trans v.end'
    apply (v.floor (Nat.lt_succ_self _) (Stretch.shift_thin v.cut _ (lt m))).mpr
    have g' := Stretch.shift_thin v.cut 1 (lt m)
    refine ⟨(admit_same (show Same Z Y ((Stretch.shift a 1).up x) by rw [v.fx];exact sy)
      ((Stretch.shift a 1).strict g')
      ((Stretch.shift a 1).strict (Nat.lt_of_le_of_lt ((Stretch.shift a 1).dn_mono (le m)) g'))).mpr ad,?_⟩
    change p.down k (pull a 1 q) (pull a 1 (a+1)) x
    rw [pull_gap (by omega) (Nat.le_refl _)]
    apply (p.right_iff (Nat.le_refl _)).mpr
    refine ⟨g,?_⟩
    rintro ⟨_,rfl,t'⟩
    have := le m
    unfold pull at t';split at t' <;> omega
  have t := v.same_after (k:=k) (q:=q) (by rw [push_base];exact e)
  exact ⟨fun h => ⟨t.mp h,b.under h⟩,fun e => t.mpr e.1⟩

end OneY.Normalization.Table
