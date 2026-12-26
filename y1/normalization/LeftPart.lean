import PerColumn

/-! # The unsplit endpoints as seen from the clone -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem Contains.before_tall (o : Ordered A) (z : Contains A a t) (l : i < a) :
    TallAt A i k q t ↔ TallAt A i k q a :=
  ⟨fun h => h.earlier o l z.le,fun h => h.trans z⟩

theorem Contains.before_path (o : Ordered A) (z : Contains A a t) (l : i < a) :
    Touch A i t ↔ Touch A i a :=
  ⟨fun h => o.interval h l z.le,fun h =>
    ((show Contains A i a from .inr h).trans z).to_touch (Nat.lt_of_lt_of_le l z.le)⟩

namespace Division
variable (v' : Division A B a H g x)
include v'

theorem prefix_bit (l : a < t) (w : t ≤ x) (b : i < a) :
    B k q i (t+1) ↔ A k q i t := by
  constructor
  · intro e
    have h := v'.old_image l w e
    rwa [pull_left 1 (Nat.le_of_lt b),pull_left 1 (Nat.le_trans (le e) (Nat.le_of_lt b))] at h
  intro e
  by_contra z
  have r : q < a := Nat.lt_of_le_of_lt (le e) b
  obtain ⟨_,_,_,_,_,h⟩ := v'.image_miss l w e
    (by rw [push_left 1 b,push_left 1 r];exact z)
  rcases h with ⟨j,_⟩|⟨j,_⟩ <;> omega

theorem middle_bit (l : a < t) (w : t ≤ x) :
    B k q a (t+1) ↔ B k q a (a+1) ∧ A k q a t := by
  constructor
  · intro e
    have h := v'.old_image l w e
    rw [pull_left _ (le e),pull_left _ (Nat.le_refl _)] at h
    exact ⟨v'.support ⟨_,by omega,e⟩,h⟩
  rintro ⟨b,e⟩
  have t' := le e
  have u : ∀ Y, Slide A Y a 1 (t+1) → Same B Y (a+1+1) → Y k q a (t+1) := by
    intro Y p s
    rw [← push_right 1 (Nat.le_of_lt l),shift_middle p (Nat.lt_succ_self _) l
      (Nat.le_refl _) (Nat.lt_succ_self _),pull_left 1 t']
    exact ⟨(s (Nat.lt_succ_self _)).mp b,e⟩
  rcases Nat.eq_or_lt_of_le w with w|w
  · subst t
    obtain ⟨K,r,y,s,z,h⟩ := v'.ending
    obtain ⟨Y,p,f⟩ := h.info
    refine f.trim.iff.mpr ⟨u Y p (f.trim.pre.restrict (by omega)),?_⟩
    have m := h.old.high e
    have r' : r ≤ s := by
      rcases h.row with u|⟨_,_,_⟩
      · rw [u];unfold push;split <;> omega
      omega
    have z' : y ≤ z := by
      rcases h.place with u|⟨_,_,_⟩
      · rw [u];unfold push;split <;> omega
      omega
    unfold Under;omega
  exact u B (v'.slide.restrict w) (Same.refl _ _)

theorem original_peak (o : Ordered A) (l : a < t) (w : t ≤ x)
    (y : i ≤ a) (e : Top B (t+1) k i) : Top A t k i := by
  obtain ⟨K,r,_,p⟩ := (v'.high.1.earlier o l w).path.peak
  obtain ⟨q,_,b,f,_⟩ := v'.give_top l w p
  obtain ⟨_,z⟩ := e
  obtain ⟨u,g',_⟩ := b.unique z
  have r' : r = i := by
    rcases f with e|⟨_,_⟩
    · unfold push at e;split at e <;> omega
    omega
  rw [← u,← r'];exact ⟨_,p⟩

theorem fixed_top (l : a < t) (w : t ≤ x) (u : i < a) (g : Top A t k i) : Top B (t+1) k i := by
  obtain ⟨_,p⟩ := g
  obtain ⟨_,_,z,b,_⟩ := v'.give_top l w p
  rcases b with e|⟨e,_⟩
  · rw [push_left _ u] at e;rw [← e];exact ⟨_,z⟩
  omega
end Division
namespace Division
variable (v' : Division A B a H g x)
include v'

theorem later_path (u : i ≤ a) (l : x < t) : Touch B i (t+1) ↔ Touch A i t := by
  have c := v'.left
  obtain ⟨S,z,b⟩ := v'.skipped
  have eq := (b.paths (i:=i) (t:=t-(x-a))).trans z.paths.symm
  rw [push_left _ (by omega : i < a+1),push_left _ (by omega : i < a+1),
      push_right _ (by omega : a+1 ≤ t-(x-a)),push_right _ (by omega : a+1 ≤ t-(x-a)),
      show t-(x-a)+(x-a)=t by omega,show t-(x-a)+(x+1-a)=t+1 by omega] at eq
  exact eq

theorem later_high (u : i ≤ a) (l : x < t) : TallAt B i k i (t+1) ↔ TallAt A i k i t := by
  have c := v'.left
  obtain ⟨S,z,b⟩ := v'.skipped
  have eq := (b.tall_at (i:=i) (t:=t-(x-a)) (r:=i) (K:=k)).trans z.tall_at.symm
  rw [push_left _ (by omega : i < a+1),push_left _ (by omega : i < a+1),
      push_right _ (by omega : a+1 ≤ t-(x-a)),push_right _ (by omega : a+1 ≤ t-(x-a)),
      show t-(x-a)+(x-a)=t by omega,show t-(x-a)+(x+1-a)=t+1 by omega] at eq
  exact eq
end Division

end OneY.Normalization.Table
