import ScaleLastSides

/-!
Preservation of marks held fixed through all parts of an active rewrite.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e : Nat}
  {K J H P k L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {w : Gate A} {plan : Plan w}
namespace Assembly
variable (h : Assembly plan S F B c) (v' : Shortest A w.a w.m w.last)
  (f : Mark A d i J) (l : i ≤ w.a) (p' : Touch B i w.x)
include h v' f l p'
local notation "μ" => push w.a w.d
theorem old_last (b : B (P.tip d 0) d i) (u : i ≤ j) (e : Edge B j w.x k)
    (r : P.tip d 0 ≤ k) (q : k < P.tip i 0) :
    k = P.tip d 0 ∧
    (¬Edge B d i (P.tip d 0) → LastIn B i w.x ∧ Top B w.x (P.tip d 0)) ∧
    (TallAt B j (P.tip d 0) w.x → ¬Live B w.x ∧ Top B w.x (P.tip d 0)) := by
  have y := h.segment v'
  by_cases top : Top B w.x (P.tip d 0)
  case neg =>
    have t : k = P.tip d 0 ∧ Edge B d i (P.tip d 0) ∧ ¬TallAt B j (P.tip d 0) w.x := by
      rcases le_or_gt j plan.y with z|z
      · exact h.earlier_old v' f l p' b u e z top r q
      exact h.later_old v' f l p' b u e z top r q
    exact ⟨t.1,fun z => False.elim (z t.2.1),fun z => False.elim (t.2.2 z)⟩
  obtain ⟨_,g⟩ := top
  have g' := le_antisymm (g.high e.bit).1 r
  subst k
  refine ⟨rfl,fun z => ⟨?_,_,g⟩,fun _ => ⟨y.stops w.cut (Nat.le_refl _),_,g⟩⟩
  have eq := (y.peak.unique g).1
  have s := l.trans_lt w.cut
  have n : ¬Edge A d i (P.tip d 0) := fun z' => z (z'.change h.pre s)
  have n' := (h.pre s).mp b
  have t := h.old_path l p'
  have m := f.parent.path.lt
  have m' := Nat.lt_of_lt_of_le m l
  have p : plan.K.q = d := by rw [eq];rfl
  have deg : plan.K.deg = 0 := by rw [eq];rfl
  by_cases cut : plan.Cut
  · exact h.keep_cut f l t (by rw [eq];exact n') (by rw [eq];exact n) p cut
  have a' : Slide B A w.a w.d (w.x+1) :=
    (plan.exact_shift (p.trans_lt m') cut (fun _ => deg)).source h.block
  have t' := (a'.edge (Nat.lt_succ_self _)).mpr e
  rw [push_right w.cut.le,map_left (Table.valid b) (show (P.tip d 0).size ≤ w.a from m')] at t'
  have z' := (f.old n' (Nat.le_trans u (show j ≤ μ j by unfold push;split <;>omega))
    t t' le_rfl (Addr.tip_left P m 0 0)).2.1 n
  exact h.keep_early l t z'.1 (p.trans_lt m) cut (by rw [eq];exact f.high_before n' n) deg

theorem at_last : AtDesc B d i J w.x :=
  ⟨fun _ live => False.elim ((h.stops w.cut (Nat.le_refl _)) live),
    fun ⦃_⦄ => h.face_last v' f l p',
    fun ⦃_ _ _⦄ => h.old_last v' f l p'⟩

omit v' p' in
theorem past_cut (t' : w.x < t) (u : Touch B i t) : TailSafe B d i J t := by
  rcases Nat.lt_or_ge t F.n with z|z
  · have := h.width.2
    have g : t = w.x+1 := by omega
    subst t
    exact h.spacer_mark z l u f
  exact h.safe_suffix f l z u

omit p' in
theorem fixed : Mark B d i J := by
  have g := Nat.lt_of_le_of_lt l w.cut
  apply f.combine g h.pre
  · intro t b
    rcases Nat.lt_trichotomy t w.x with z|z|z
    · exact h.before_cut v' f l z b
    · subst t;exact h.at_last v' f l b
    exact (h.past_cut f l z b).1
  intro k t b e q
  rcases Nat.lt_trichotomy t w.x with z|z|z
  · exact w.pre_pass v' h.pre z _ _
  · subst t;exact h.shield_end v' f l ((h.pre g).mp b) e q
  exact False.elim ((h.past_cut f l z e.1.path).2 b e q)
end Assembly

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Assembly.fixed
