import ScaleForest

/-!
An independent insertion preserves every address on the ancestral path and its full contraction.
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
variable {h h' : Bar}
def Bar.map (h : Bar) (f : Nat → Nat) :=
  match h with
  | .base => Bar.base
  | .row K => Bar.row (K.map f)

namespace Ins
variable (v' : Ins A B a x)
include v'
local notation "μ" => push a x
local notation "π" => pull a x

theorem kept' (e : Contains B j (μ i)) : μ (π j) = j := by
  rcases e with rfl|e
  · rw [pull_push]
  exact v'.kept e

theorem tracks (q : ∀ j, p₀ (μ j) = o j) :
    Tracks A B o p₀ (μ) i (μ i) j := by
  refine ⟨(q j).symm,?_,?_⟩
  · intro e r h l
    obtain ⟨r',rfl⟩ : ∃ m, r = μ m := ⟨_,(v'.kept' h).symm⟩
    rw [q,q]
    exact e (v'.contains.mp h) (push_less.mp l)
  intro e r h l
  rw [← q,← q r]
  exact e (v'.contains.mpr h) (push_less.mpr l)

theorem price_eq (q : ∀ j, p₀ (μ j) = o j) :
    price B p₀ (μ i) (K.map (μ)) = price A o i K := by
  have z : K.On (Tracks A B o p₀ (μ) i (μ i)) := by
    induction K with
    | sky => trivial
    | tip P j d ih => exact ⟨ih,v'.tracks q⟩
  unfold price
  rw [collapse_map z]

theorem places : Loc B (μ i) (K.map (μ)) ↔ Loc A i K := by
  cases K with
  | sky => exact ⟨fun e => False.elim (e.pos rfl),fun e => False.elim (e.pos rfl)⟩
  | tip P j d =>
    constructor
    · intro l
      refine ⟨(Addr.map_valid (pushMono a x)).mp l.valid,?_⟩
      rcases l.atCol with b|⟨_,_,e,h⟩
      · exact .inl (v'.rel.mp b)
      simp only [Addr.map_tip,Addr.tip.injEq] at e
      obtain ⟨rfl,r,rfl⟩ := e
      obtain rfl := (pushMono _ _).injective r
      refine .inr ⟨_,_,rfl,?_⟩
      by_cases z : P = .sky
      · exact .inl z
      exact .inr (v'.rel.mp (by rw [← Addr.q_map (f:=μ) z]; exact h.resolve_left (mt Addr.map_eq_sky.mp z)))
    intro l
    refine ⟨(Addr.map_valid (pushMono a x)).mpr l.valid,?_⟩
    rcases l.atCol with b|⟨_,_,e,h⟩
    · exact .inl (v'.rel.mpr b)
    obtain ⟨rfl,rfl,rfl⟩ := Addr.tip.inj e
    refine .inr ⟨_,_,rfl,?_⟩
    rcases h with rfl|h
    · exact .inl rfl
    right
    rw [Addr.q_map (Table.pos h)]
    exact v'.rel.mpr h

theorem rowAt :
    (Loc B (μ i) (K.map (μ)) ∧ Admissible (μ i) (K.map (μ))) ↔
      (Loc A i K ∧ Admissible i K) := by
  rw [v'.places]
  exact and_congr_right fun l => by
    simp only [Admissible,Addr.q_map l.pos,Addr.deg_map,(pushMono a x).injective.eq_iff]

theorem at_bar (q : h.allowed B (μ i)) : ∃ h' : Bar, h = h'.map (μ) := by
  cases h with
  | base => exact ⟨.base,rfl⟩
  | row k =>
    obtain ⟨g,rfl⟩ := v'.free.closed.oldLoc (i:=i) (g:=k) q.1
    exact ⟨.row g,rfl⟩

theorem fee_eq (w : B.Ordered) (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    fee B p₀ (μ i) = fee A o i := by
  rcases fee.spec A o i with e|⟨d,k,u,z,_⟩
  case inr =>
    rw [(v'.mark_forward l z).bill (show p₀ (μ d) = p₀ (μ i) by rw [q,q,u]),v'.price_eq q,z.bill u]
  rcases fee.spec B p₀ (μ i) with y|⟨d,k,u,z,_⟩
  · rw [e,y]
  obtain ⟨g,r,rfl,rfl,_⟩ := v'.old z.label.bit
  have t := v'.mark_back w l z
  rw [z.bill u,v'.price_eq q]
  rw [q,q] at u
  exact (t.bill u).symm

theorem valid_bar (w : B.Ordered) (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    (h.map (μ)).valid B p₀ n (μ i) ↔ h.valid A o n i := by
  cases h with
  | base => exact Iff.rfl
  | row K => simp only [Bar.valid,Bar.map,v'.rowAt,v'.fee_eq w l q,v'.price_eq q]

theorem cut_bar :
    (h.map (μ)).cut B (μ i) (k.map (μ)) ↔ h.cut A i k := by
  cases h with
  | base => exact Iff.rfl
  | row K =>
    have s : Static B (μ i) (K.map (μ)) ↔ Static A i K := by
      by_cases e : K = .sky
      · subst K
        constructor <;> rintro _ _ ⟨_,r,_,l,_⟩ <;> exact (not_lt.mpr r.le_sky) l
      exact v'.static e
    have m := Addr.strict (pushMono a x)
    simp only [Bar.map,Bar.cut,m.lt_iff_lt,m.injective.eq_iff,s]

theorem strong_bar : Strong B (μ i) (h.map (μ)) (μ t) ↔ Strong A i h t := by
  constructor
  · rintro ⟨k,b,g⟩
    obtain ⟨k,rfl,z⟩ := v'.project_bit b
    exact ⟨_,z,v'.cut_bar.mp g⟩
  rintro ⟨k,b,g⟩
  exact ⟨_,v'.rel.mpr b,v'.cut_bar.mpr g⟩

theorem selected_bar : SelectedAt B (μ i) (h.map (μ)) (μ t) ↔ SelectedAt A i h t := by
  constructor
  · rintro ⟨j,g,b⟩
    have e := v'.kept' b
    exact ⟨π j,v'.strong_bar.mp (by rw [e];exact g),v'.contains.mp (by rw [e];exact b)⟩
  rintro ⟨j,g,b⟩
  exact ⟨_,v'.strong_bar.mpr g,v'.contains.mpr b⟩

theorem span_bar (w : B.Ordered) (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    Zone B p₀ n (μ i) (h.map (μ)) (μ t) ↔ Zone A o n i h t :=
  ⟨fun e => ⟨(v'.valid_bar w l q).mp e.valid,v'.selected_bar.mp e.under⟩,
   fun e => ⟨(v'.valid_bar w l q).mpr e.valid,v'.selected_bar.mpr e.under⟩⟩

theorem grade_eq (w : B.Ordered) (l : a ≤ i) (q : ∀ j, p₀ (μ j) = o j) :
    (h.map (μ)).grade B p₀ n M (μ i) = h.grade A o n M i := by
  unfold Bar.grade Table.grade
  cases h <;> simp only [Bar.rate,Bar.map,v'.fee_eq w l q,v'.price_eq q,q]

end Ins

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Ins.price_eq
