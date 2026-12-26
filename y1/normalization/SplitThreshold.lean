import SplitCapacity

/-! # Reading a threshold before the split, including its inserted row -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

theorem pull_succ (v : a ≤ i) : pull a 1 (i+1) = i := by
  rw [← push_right 1 v,pull_push]

namespace Division
variable (v' : Division A B a H g x) (c' : Chart A o n M) (quiet : Static A a H g)
include v'
local notation "μ" => push a 1
local notation "π" => pull a 1

theorem clone_fee (w : Ordered A) (q : Static A a H g) :
    fee B (o ∘ π) n (a+1) = price o n H g := by
  rw [(v'.mark w q).bill (show (o ∘ π) a = (o ∘ π) (a+1) by
    simp only [Function.comp_apply,pull_succ (Nat.le_refl _),pull_left _ (Nat.le_refl _)]),price,price,
    Function.comp_apply,pull_left _ (le v'.link)]

theorem old_row (l : a ≤ i) (u : i < x) (b : RowAt B (i+1) k q) :
    RowAt A i k (π q) := by
  rcases b with rfl|b
  · exact .inl (pull_succ l)
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (lt b)) with rfl|t
    · exact .inl (pull_left _ (Nat.le_refl _))
    rw [pull_left _ (Nat.le_of_lt t)]
    exact .inr ((v'.same (Nat.lt_succ_self _)).mp ((v'.earlier t).mp b))
  exact .inr (v'.old_image l (Nat.le_of_lt u) b)


include c' quiet in
theorem inserted (l : a ≤ i) (u : i < x)
    (b : (Bar.row k a).valid B (o ∘ π) n (i+1)) : HighAt A a k i := by
  have e := v'.cap (v'.clone.height v'.valid (Nat.succ_le_succ l)
    (b.1.resolve_left (by omega)))
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · have y := b.2
    rw [v'.clone_fee c'.ord quiet] at y
    unfold price at y
    rw [Function.comp_apply,pull_left _ (Nat.le_refl _)] at y
    rcases e with h|⟨rfl,h⟩
    · have z := (c'.tags (v'.high.1.path.live c'.ord)).bound
      have f : price o n k a < price o n H g := price.up z h
      unfold price at f;omega
    have := le v'.link
    have : g = a := by omega
    subst g;omega
  exact high_iff_tall.mpr ((v'.high.1.earlier c'.ord l (Nat.le_of_lt u)).lower_key e)

include c' quiet in
theorem pull_key (l : a ≤ i) (u : i < x)
    (b : (Bar.row K r).valid B (o ∘ π) n (i+1))
    (h : (Bar.row K r).cut B (i+1) k q) :
    (Bar.row K (π r)).cut A i k (π q) := by
  change K < k ∨ K = k ∧ (r < q ∨ r = q ∧ HighAt B r K (i+1)) at h
  change K < k ∨ K = k ∧ (π r < π q ∨ π r = π q ∧ HighAt A (π r) K i)
  rcases h with h|⟨rfl,h⟩
  · exact .inl h
  right;refine ⟨rfl,?_⟩
  have le' : r ≤ q := by omega
  rcases Nat.eq_or_lt_of_le (pull_mono a 1 le') with t|t
  case inr => exact .inl t
  right;refine ⟨t,?_⟩
  by_cases e : r = a
  · subst r
    rw [pull_left _ (Nat.le_refl _)]
    exact v'.inserted c' quiet l u b
  have y : μ (π r) = r := by unfold push pull;repeat' split <;> first | omega | skip
  have eq : r = q := Nat.le_antisymm le'
    (by rw [← y,t];exact (Stretch.shift a 1).infl q)
  have f := (h.resolve_left (by omega)).2
  have z := v'.slide.static (r:=π r) (K:=K) l u v'.valid v'.same
    (c'.ord.between (.inr v'.high.1.path) l (Nat.le_of_lt u))
  rw [push_right _ l,y] at z
  exact Classical.byContradiction (fun v => z.mpr v f)

include c' quiet in
theorem select_row (l : a ≤ i) (u : t ≤ x) (v : Span B (o ∘ π) n (i+1) (.row K r) (t+1)) :
    SelectedAt A i (.row K (π r)) t := by
  obtain ⟨j,⟨_,_,b,h⟩,f⟩ := v.under
  have e := lt b
  have t' := f.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have z := v'.old_image (by omega : a < j) (by omega : j ≤ x) b
  rw [pull_succ l] at z
  exact ⟨j,⟨_,_,z,v'.pull_key c' quiet l (by omega) v.valid h⟩,(v'.route' c'.ord (by omega) u).mp f⟩
end Division

end OneY.Normalization.Table
