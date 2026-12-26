import Segment

/-! # The old row of an internal mark under a projection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem Child.face_end (c : Child B d i) (p : Peak B x K r y)
    (u : Touch B i x) (b : B k q d x) (z : ¬B k q i x)
    (f : ∀ ⦃t⦄, t < x → Touch B i t → B k q d t → LastIn B i t ∨ B k q i t)
    (o : Ordered B) : y ≤ d := by
  by_contra v
  have l : d < y := Nat.lt_of_not_ge v
  have g := touch p.bit
  have t := c.path.lt
  obtain ⟨w,h⟩ := (p.before l).mp b
  rcases Nat.lt_trichotomy i y with a'|a'|a'
  · rcases f p.left (u.earlier g a') w with e|e
    · exact e (o.interval u (by omega) p.left)
    exact z ((p.before a').mpr ⟨e,h⟩)
  · subst i
    exact z (p.lower_path b (Nat.le_trans (le b) (Nat.le_of_lt l)))
  exact c.last l (g.earlier u a')

theorem Child.old_end (c : Child B d i) (p : Peak B x K r y)
    (l : i ≤ j) (u : Edge B j x k d) (t : RowAt B j k i)
    (w : j < y) (o : Ordered B) (n : ¬ Top B x k d) :
    Edge B j y k d := by
  obtain ⟨b,g⟩ := (p.before w).mp u.bit
  refine c.no_gap o l b t ?_
  intro a
  have v := c.no_root o p.bit (Nat.le_trans l (Nat.le_of_lt (Nat.lt_trans w p.left)))
  have m : ¬(k = K ∧ d = r) := by rintro ⟨rfl,rfl⟩;exact n ⟨_,p⟩
  have h := u.high ((p.before w).mpr ⟨a,by omega⟩)
  have := c.path.lt;omega

namespace Segment
variable (v' : Segment A B a L x K r y)
include v'
local notation "μ" => push a L

theorem face_before (l : a ≤ d) (w : d < i) (u : t < x)
    (h : Faces A (μ d) (μ i)) (z : Touch B i t) (b : B k q d t) (n : ¬B k q i t) :
    LastIn B i t ∧ ∀ ⦃K r y⦄, Peak B t K r y → y ≤ d := by
  obtain ⟨f,g⟩ := h ((v'.prior.path u).mpr z) ((shift_image v'.prior u).mpr b)
    (fun e => n ((shift_image v'.prior u).mp e))
  have := z.lt
  exact ⟨v'.last (by omega) (by omega) (Nat.le_of_lt u) f,
    fun ⦃_ _ _⦄ e => push_order.mp (g (v'.peak_at (by omega) u e))⟩

theorem faces (l : a ≤ d) (c : Child B d i) (w : i ≤ x)
    (h : Faces A (μ d) (μ i)) : Faces B d i := by
  intro t k q f b n
  have z := c.path.lt
  rcases Nat.eq_or_lt_of_le (v'.inside (by omega) w f) with e|e
  · subst t
    refine ⟨v'.stops (by omega) w,?_⟩
    intro k' r' y' p
    apply c.face_end p f b n _ v'.valid
    intro u j t y
    by_cases g : B k q i u
    · exact .inr g
    exact .inl (v'.face_before l z j h t y g).1
  exact v'.face_before l z e h f b n

theorem old_before (l : a ≤ d) (w : d < i) (u : t < x)
    (h : OldRows A (μ d) (μ i)) (b : B k d d i) (e : i ≤ j) (p : Touch B i t)
    (f : Edge B j t k d) :
    (¬Edge B d i k d → LastIn B i t ∧ Top B t k d) ∧
    (TallAt B j k d t → ¬Live B t ∧ Top B t k d) := by
  have t' := p.lt
  have s := Nat.lt_trans t' u
  have g := h ((shift_image v'.prior s).mpr b) (push_mono a L e)
    ((v'.prior.path u).mpr p) ((v'.prior.edge u).mpr f)
  constructor
  · intro n
    obtain ⟨l',q⟩ := g.1 (fun e => n ((v'.prior.edge s).mp e))
    exact ⟨v'.last (by omega) (by omega) (by omega) l',
      v'.top_at (by omega) u q p⟩
  intro r'
  obtain ⟨l',q⟩ := g.2 ((v'.prior.tall (by omega) u).mpr r')
  exact ⟨fun z => l' ((v'.live (by omega) u).mpr z),v'.top_at (by omega) u q p⟩

theorem can_use (l : a ≤ d) (w : d < i) (h : Mark A (μ d) (μ i) J s)
    (p : Touch B i x) (u : i ≤ j) (f : B k d j x) : RowAt B j k i := by
  have g := lt f
  have j' := touch f
  have ti := (show Contains B i x from .inr p).earlier (.inr j') u
  have t := (v'.prior.path' g).mpr ti
  have v := (v'.live (by omega) g).mpr (j'.live v'.valid)
  have y : A k (μ d) (μ d) (μ j) :=
    (shift_image v'.prior g).mpr (source f (by omega))
  rcases Nat.eq_or_lt_of_le u with eq|eq
  · exact .inl eq
  exact .inr ((shift_image v'.prior g).mp
    (h.request v'.original (t.to_touch (push_strict a L eq)) v y))

theorem old_rows (l : a ≤ d) (w : d < i) (g : i < x)
    (h : Mark A (μ d) (μ i) J s) (c : Child B d i) : OldRows B d i := by
  intro k j t b e p f
  have n := Nat.le_of_lt g
  rcases Nat.eq_or_lt_of_le (v'.inside (by omega) n p) with eq|eq
  case inr => exact v'.old_before l w eq h.old b e p f
  subst t
  have end' := v'.stops (show a < i by omega) n
  have leaf := end'.leaf (.inr p)
  by_cases z : Top B x k d
  · exact ⟨fun _ => ⟨end',z⟩,fun _ => ⟨leaf,z⟩⟩
  rcases Nat.lt_trichotomy j y with j'|j'|j'
  · have u := v'.can_use l w h p e f.bit
    have a' := c.old_end v'.peak e f u j' v'.valid z
    have t := v'.valid.interval p (by omega : i < y) (Nat.le_of_lt v'.peak.left)
    have h' := v'.old_before l w v'.peak.left h.old b e t a'
    have q := (touch v'.peak.bit).live v'.valid
    exact ⟨fun v => False.elim ((h'.1 v).1.leaf (.inr t) q),
      fun v => False.elim ((h'.2 (v.earlier v'.valid j' (Nat.le_of_lt v'.peak.left))).1 q)⟩
  · subst j
    obtain ⟨rfl,rfl⟩ := f.unique v'.peak.edge
    exact False.elim (z ⟨_,v'.peak⟩)
  have b' := (shift_image v'.prior g).mpr b
  have t := (v'.end_path (show a ≤ i by omega)).mpr p
  have f' := v'.end_edge j' f
  have y' := h.old b' (push_mono _ _ e) t f'
  constructor
  · intro v
    have u := y'.1 fun u => v ((v'.prior.edge g).mp u)
    exact ⟨end',v'.top_end l f.bit u.2⟩
  intro v
  obtain ⟨b0,k0,q0,v0,w0,z0,y0⟩ := v.direct v'.valid
  rcases w0 with eq|m
  · subst b0;have := f.high z0;omega
  have v1 : TallAt B j k d b0 := ⟨_,_,_,z0,y0,.inl rfl⟩
  have v2 := (v'.prior.tall (by omega : a ≤ j) m.lt).mpr v1
  have t' := (v'.end_path (by have := v0.path.lt;omega : a ≤ b0)).mpr m
  exact ⟨leaf,v'.top_end l f.bit (y'.2 (v2.trans (.inr t'))).2⟩
end Segment

end OneY.Normalization.Table
