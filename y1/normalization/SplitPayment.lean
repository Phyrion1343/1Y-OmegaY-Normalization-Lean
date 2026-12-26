import SplitThreshold

/-! # The estimates inside a split branch, including the clone -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

theorem Slide.edge_down (z : Slide A B a L x) (u : i < x)
    (f : Edge B (push a L d) (push a L i) k q) : Edge A d i k (pull a L q) := by
  have m := z.at_image u f.bit
  have b := f.high ((shift_image z u).mpr m)
  have e := (Stretch.shift a L).infl q
  change q ≤ push a L (pull a L q) at e
  have j : push a L (pull a L q) = q := by omega
  exact (z.edge u).mp (by rw [j];exact f)

theorem Chart.fee_from (v' : Chart A o n M) (l : Live A i)
    (t : Child A d i) (f : Edge A d i k r) (e : o d = o i) :
    fee A o n i = price o n k r := by
  obtain ⟨_,_,p⟩ := ((v'.tags l).above t).2 e
  obtain ⟨rfl,rfl⟩ := f.unique p.label
  exact p.bill e _

namespace Division
variable (v' : Division A B a H r x)
include v'
local notation "μ" => push a 1
local notation "π" => pull a 1

theorem pull_fee (w : Chart A o n M) (l : a < i) (u : i < x) (v : Live A i) :
    fee B (o ∘ π) n (i+1) ≤ fee A o n i := by
  rcases fee.spec B (o ∘ π) n (i+1) with z|⟨d,k,q,e,f,g'⟩
  · rw [z];exact Nat.zero_le _
  have h : a+1 ≤ d := Nat.le_of_not_lt fun y =>
    f.parent.last y (v'.path l (Nat.le_of_lt u))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have t : a ≤ d := by omega
  have y := (v'.branch w.ord t (Nat.le_of_lt u)).mp f.parent
  have b := v'.slide.edge_down (d:=d) (k:=k) (q:=q) u
    (by rw [push_right 1 t,push_right 1 (Nat.le_of_lt l)];exact f.label)
  change o (π (d+1)) = o (π (i+1)) at e
  rw [pull_succ t,pull_succ (Nat.le_of_lt l)] at e
  rw [g',w.fee_from v y b e]
  exact Nat.le_refl _

theorem split_clean {h h' : Bar} (l : a ≤ i) (u : t ≤ x)
    (p : Clean A i h t)
    (z : ∀ ⦃d j⦄, Over B (i+1) d (j+1) → j+d ≤ t →
      h'.test B (i+1) (i+1+d) → h.test A i (i+d)) :
    Clean B (i+1) h' (t+1) := by
  intro v d j f y b e
  have g := e.start
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  refine p (by omega) (by omega) ?_ (v'.pull_return e (by omega) (by omega))
  intro eq
  subst v
  exact z e (by omega) (b rfl)


theorem clean_clone (u : t ≤ x) (p : Clean A a (.row H r) t) :
    Clean B (a+1) .base (t+1) := by
  apply v'.split_clean (Nat.le_refl _) u p
  intro d j h f _
  have v := h.start
  have w := h.width
  have e := (shift_anchor h.prior v (Nat.lt_succ_self _)).mpr v'.link
  rw [show a+1+d = a+d+1 by omega] at e
  have b := v'.old_image (by omega : a < a+d) (by omega : a+d ≤ x) e
  rw [pull_left _ (Nat.le_refl _),pull_left _ (le v'.link)] at b
  exact b

theorem clean_pull (l : a ≤ i) (u : t ≤ x) (p : Clean A i (.row K (π q)) t) :
    Clean B (i+1) (.row K q) (t+1) := by
  apply v'.split_clean l u p
  intro d j h f b
  have v := h.start
  have w := h.width
  change B K q (i+1) (i+1+d) at b
  rw [show i+1+d = i+d+1 by omega] at b
  have e := v'.old_image (by omega : a < i+d) (by omega : i+d ≤ x) b
  rw [pull_succ l] at e
  exact e

theorem moved_pay {h h' : Bar} (w : Ordered A)
    (l : a ≤ i) (b : i < t) (u : t ≤ x)
    (p : Paid A o D M L i h t) (z : Clean A i h t → Clean B (i+1) h' (t+1)) :
    Paid B (o ∘ π) D M L (i+1) h' (t+1) :=
  p.move (Nat.le_of_eq (v'.degree_move w l u)) (fun _ => v'.locked w l u)
    z (fun _ => Nat.le_of_lt (gauge.deeper (v'.depth_grows l (Nat.lt_of_lt_of_le b u)) _ _ _))
end Division


namespace Division
variable (v' : Division A B a H r x)
include v'
local notation "π" => pull a 1

theorem middle_paid {h : Bar} (z : Source A o n M L g) (quiet : Static A a H r)
    (l : a ≤ i) (u : t ≤ x)
    (y : Span B (o ∘ π) n (i+1) h (t+1)) (e : g ≤ h.grade B (o ∘ π) n M (i+1)) :
    Paid B (o ∘ π) (n*stride n M) M L (i+1) h (t+1) := by
  have m : i < t := Nat.lt_of_succ_lt_succ y.lt
  have t' := Nat.lt_of_lt_of_le m u
  have b := (v'.route z.ord l u).mp y.path
  have f : (o ∘ π) (i+1) = o i := by rw [Function.comp_apply,pull_succ l]
  cases h with
  | row K q =>
    have s := v'.select_row z.toChart quiet l u y
    have a' := v'.old_row l t' y.valid.1
    have e' : g ≤ (Bar.row K (π q)).grade A o n M i :=
      e.trans (grade.mono (Nat.le_of_eq f) (Nat.le_refl _))
    exact v'.moved_pay z.ord l m u (z.back s a' e') (v'.clean_pull l u)
  | base =>
    rcases Nat.eq_or_lt_of_le l with eq|eq
    · subst i
      have e' : g ≤ (Bar.row H r).grade A o n M a :=
        e.trans (grade.mono (Nat.le_of_eq f) (Nat.le_of_eq (v'.clone_fee z.ord quiet)))
      have b' := (v'.high.1.earlier z.ord m u).under
      exact v'.moved_pay z.ord (Nat.le_refl _) m u (z.back b' (show RowAt A a H r from
        (at_row v'.link).change v'.same.symm (Nat.lt_succ_self _)) e') (v'.clean_clone u)
    have e' : g ≤ Bar.base.grade A o n M i :=
      e.trans (grade.mono (Nat.le_of_eq f) (v'.pull_fee z.toChart eq t' (b.live z.ord)))
    exact v'.moved_pay z.ord l m u (z.account i (.tree b) e')
      fun b' => v'.split_clean l u b' (fun ⦃_ _⦄ _ _ _ => trivial)
end Division

end OneY.Normalization.Table
