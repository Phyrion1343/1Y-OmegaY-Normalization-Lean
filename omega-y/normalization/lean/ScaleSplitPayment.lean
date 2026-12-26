import ScaleSplitThreshold

/-!
Transfer of budgets in a division. The clone's base charge comes from the splitting threshold.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Slide.edge_down (z : Slide A B a L x) (u : i < x)
    (f : Edge B (push a L d) (push a L i) k) : ∃ K, Edge A d i K ∧ k = K.map (push a L) := by
  obtain ⟨K,b,t⟩ := z.at_image u f.bit
  obtain rfl := le_antisymm t (f.high (z.carry u b))
  exact ⟨K,(z.edge u).mp f,rfl⟩

theorem Chart.fee_from (v' : Chart A o n M) (l : Live A i)
    (t : Child A d i) (f : Edge A d i k) (e : o d = o i) :
    fee A o i = price A o d k := by
  obtain ⟨_,p⟩ := ((v'.tags l).above t).2 e
  obtain rfl := f.unique p.label
  exact p.bill e

namespace Division
variable (v' : Division A B a H x)
include v'
local notation "μ" => push a 1
local notation "π" => pull a 1

theorem pull_fee (w : Chart A o n M) (l : a < i) (u : i < x) (v : Live A i) :
    fee B (o ∘ π) (i+1) ≤ fee A o i := by
  rcases fee.spec B (o ∘ π) (i+1) with z|⟨d,k,e,f,g'⟩
  · rw [z];exact bot_le
  have h : a+1 ≤ d := Nat.le_of_not_lt fun y =>
    f.parent.last y (v'.path l u.le)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have t : a ≤ d := by omega
  have y := (v'.branch w.ord t u.le).mp f.parent
  obtain ⟨K,b,rfl⟩ := v'.slide.edge_down (d:=d) (k:=k) u
    (by rw [push_right t,push_right l.le];exact f.label)
  change o (π (d+1)) = o (π (i+1)) at e
  rw [pull_succ t,pull_succ l.le] at e
  rw [g',w.fee_from v y b e,v'.exact_price t (y.path.lt.trans u)]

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


theorem clean_clone (adm : Admissible a H) (u : t ≤ x) (p : Clean A a (.row H) t) :
    Clean B (a+1) .base (t+1) := by
  apply v'.split_clean (Nat.le_refl _) u p
  intro d j h f _
  have v := h.start
  have w := h.width
  have e := (h.prior.late v le_rfl (Nat.lt_succ_self a)).mpr v'.link
  rw [show a+1+d = a+d+1 by omega] at e
  have b := v'.slide.next_follows (by omega : a+d < x) (by omega) e
  apply v'.old_image le_rfl (by omega : a+d ≤ x) b
  rcases (le v'.link).eq_or_lt with z|z
  · exact round_start (Table.valid v'.link) (Table.pos v'.link) z (adm z) (by decide)
  have eq : H.map (μ) = H := map_left (Table.valid v'.link)
    (by rw [Addr.size_eq (Table.pos v'.link)];exact z)
  have f := Round.same (pushMono a 1) (Table.valid v'.link)
  rw [eq] at f;exact f

theorem clean_pull (l : a ≤ i) (u : t ≤ x) (r : Round (μ) k K)
    (p : Clean A i (.row K) t) : Clean B (i+1) (.row k) (t+1) := by
  apply v'.split_clean l u p
  intro d j h f b
  have v := h.start
  have w := h.width
  change B k (i+1) (i+1+d) at b
  rw [show i+1+d = i+d+1 by omega] at b
  exact v'.old_image l (by omega : i+d ≤ x) b r

theorem moved_pay {h h' : Bar} (w : Ordered A)
    (l : a ≤ i) (b : i < t) (u : t ≤ x)
    (p : Paid A o D M L i h t) (z : Clean A i h t → Clean B (i+1) h' (t+1)) :
    Paid B (o ∘ π) D M L (i+1) h' (t+1) :=
  p.move (Nat.le_of_eq (v'.degree_move w l u)) (fun _ => v'.locked w l u)
    z (fun _ => Nat.le_of_lt (gauge.deeper (v'.depth_grows l (Nat.lt_of_lt_of_le b u)) _ _ _))

theorem middle_paid {h : Bar} (z : Source A o n M L g) (quiet : Static A a H) (adm : Admissible a H)
    (l : a ≤ i) (u : t ≤ x)
    (y : Zone B (o ∘ π) n (i+1) h (t+1)) (e : g ≤ h.grade B (o ∘ π) n M (i+1)) :
    Paid B (o ∘ π) (n*stride n M) M L (i+1) h (t+1) := by
  have m : i < t := Nat.lt_of_succ_lt_succ y.lt
  have t' := Nat.lt_of_lt_of_le m u
  have b := (v'.route z.ord l u).mp y.path
  have f : (o ∘ π) (i+1) = o i := by rw [Function.comp_apply,pull_succ l]
  cases h with
  | row k =>
    obtain ⟨K,loc',r⟩ := v'.old_row l t' y.valid.1.1
    have s := v'.select_row z.toChart quiet adm l u y loc' r
    have a' : (Bar.row K).allowed A i := ⟨loc',admissible_old l y.valid.1.1 y.valid.1.2 r⟩
    have e' : g ≤ (Bar.row K).grade A o n M i :=
      e.trans (grade.mono f.le (v'.rounded_price (o:=o) l t' y.valid.1.1 r).1.le)
    exact v'.moved_pay z.ord l m u (z.back s a' e') (v'.clean_pull l u r)
  | base =>
    rcases Nat.eq_or_lt_of_le l with eq|eq
    · subst i
      have e' : g ≤ (Bar.row H).grade A o n M a :=
        e.trans (grade.mono (Nat.le_of_eq f) (v'.clone_fee (o:=o) z.ord quiet adm).le)
      have b' := (v'.high.1.earlier z.ord m u).under
      exact v'.moved_pay z.ord (Nat.le_refl _) m u (z.back b' (show (Bar.row H).allowed A a from
        ⟨(v'.same.loc (Nat.lt_succ_self _)).mp (loc v'.link),adm⟩) e') (v'.clean_clone adm u)
    have e' : g ≤ Bar.base.grade A o n M i :=
      e.trans (grade.mono (Nat.le_of_eq f) (v'.pull_fee z.toChart eq t' (b.live z.ord)))
    exact v'.moved_pay z.ord l m u (z.account i (.tree b) e')
      fun b' => v'.split_clean l u b' (fun ⦃_ _⦄ _ _ _ => trivial)
end Division

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.middle_paid
