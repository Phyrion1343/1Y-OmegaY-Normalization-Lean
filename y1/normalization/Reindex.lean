import AcrossRun

/-! # Reindexing thresholds across independent insertions -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

def Bar.map (h : Bar) (f : Nat → Nat) :=
  match h with
  | .base => Bar.base
  | .row K r => Bar.row K (f r)

variable {h h' : Bar}

theorem Bar.rate_eq {f : Nat → Nat} (q : ∀ j, p₀ (f j) = o j)
    (e : fee B p₀ n (f i) = fee A o n i) :
    (h.map f).rate B p₀ n (f i) = h.rate A o n i := by
  cases h with
  | base => exact e
  | row => simp only [map,rate,price,q]

theorem Bar.grade_eq {f : Nat → Nat} (q : ∀ j, p₀ (f j) = o j)
    (e : fee B p₀ n (f i) = fee A o n i) :
    (h.map f).grade B p₀ n M (f i) = h.grade A o n M i := by
  unfold Bar.grade Table.grade
  rw [Bar.rate_eq q e,q]

namespace Ins
variable (v' : Ins A B a x)
include v'
local notation "μ" => push a x
local notation "π" => pull a x

theorem kept' (e : Contains B j (μ i)) : μ (π j) = j := by
  rcases e with rfl|e
  · rw [pull_push]
  exact v'.kept e

theorem rowAt : RowAt B (μ i) k (μ q) ↔ RowAt A i k q := by
  unfold RowAt;rw [push_inj,v'.rel]

theorem at_bar (q : h.allowed B (μ i)) : ∃ h' : Bar, h = h'.map μ := by
  cases h with
  | base => exact ⟨.base,rfl⟩
  | row k r =>
    have g : RowAt B (μ i) k r := q
    exact ⟨.row k (π r),by simp only [Bar.map,v'.kept' g.path]⟩

theorem fee_eq (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) (n : Nat) :
    fee B p₀ n (μ i) = fee A o n i := by
  rcases fee.spec A o n i with e|⟨d,k,r,u,z,y⟩
  case inr =>
    rw [(v'.mark_forward l z).bill (show p₀ (μ d) = p₀ (μ i) by rw [q,q,u]),y]
    unfold price;rw [q]
  rcases fee.spec B p₀ n (μ i) with y|⟨d,k,r,u,z,y⟩
  · rw [e,y]
  have p := v'.kept z.parent.path
  have r' := v'.free.undo (root z.label.bit)
  have t := v'.mark_back (d:=π d) (r:=π r) (J:=k) l (by rw [p,r'];exact z)
  have u' : o (π d) = o i := by rw [← q,← q i,p,u]
  rw [t.bill u'] at e
  unfold price at e;omega

theorem valid_bar (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    (h.map μ).valid B p₀ n (μ i) ↔ h.valid A o n i := by
  cases h with
  | base => exact Iff.rfl
  | row K r => simp only [Bar.valid,Bar.map,v'.rowAt,v'.fee_eq l q,price,q]

theorem cut_bar :
    (h.map μ).cut B (μ i) k (μ r) ↔ h.cut A i k r := by
  cases h with
  | base => exact Iff.rfl
  | row K q =>
    have u := not_iff_not.mpr (v'.static (i:=i) (K:=K) (r:=q))
    unfold Static at u
    rw [not_not,not_not] at u
    simp only [Bar.map,Bar.cut,push_less,push_inj,u]

theorem strong_bar : Strong B (μ i) (h.map μ) (μ t) ↔ Strong A i h t := by
  constructor
  · rintro ⟨k,q,b,g⟩
    have u := v'.free.undo (root b)
    have z := v'.project_bit b
    rw [pull_push] at z
    exact ⟨_,_,z,v'.cut_bar.mp (by rw [u];exact g)⟩
  rintro ⟨k,q,b,g⟩
  exact ⟨_,_,v'.rel.mpr b,v'.cut_bar.mpr g⟩

theorem selected_bar : SelectedAt B (μ i) (h.map μ) (μ t) ↔ SelectedAt A i h t := by
  constructor
  · rintro ⟨j,g,b⟩
    have e := v'.kept' b
    exact ⟨π j,v'.strong_bar.mp (by rw [e];exact g),v'.contains.mp (by rw [e];exact b)⟩
  rintro ⟨j,g,b⟩
  exact ⟨_,v'.strong_bar.mpr g,v'.contains.mpr b⟩

theorem span_bar (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    Span B p₀ n (μ i) (h.map μ) (μ t) ↔ Span A o n i h t :=
  ⟨fun e => ⟨(v'.valid_bar l q).mp e.valid,v'.selected_bar.mp e.under⟩,
   fun e => ⟨(v'.valid_bar l q).mpr e.valid,v'.selected_bar.mpr e.under⟩⟩
end Ins

end OneY.Normalization.Table
