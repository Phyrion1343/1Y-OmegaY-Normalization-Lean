import ScaleExtraLeaf

/-!
The old terminal peak rounds to the new one. Even if the row used a skipped origin, the new root label is no larger.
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
variable {w : Gate A} {plan : Plan w}
namespace PulledInterval
variable (p' : PulledInterval plan S F B c o p₀ n M L g i h t)
include p'
local notation "μ" => push w.a w.d
local notation "π" => pull w.a w.d

theorem old_stem : Touch A w.a (μ t) := by
  have s := (p'.seg.path (Nat.le_refl _) p'.right).mpr
    ((p'.stem.trans (.inr p'.part.path)).to_touch (Nat.lt_of_le_of_lt p'.left p'.part.lt))
  rw [push_at] at s
  exact p'.seg.stem.trans s

theorem origin_back (u : Touch A q (μ t)) : p₀ (π q) ≤ o q := by
  rcases Nat.lt_trichotomy q w.a with l|l|l
  · rw [pull_left l,p'.labels.left _ (Nat.le_of_lt l)]
  · subst q;rw [pull_gap le_rfl (Nat.le_add_right _ _),p'.labels.left _ (Nat.le_refl _)]
  rcases Nat.lt_or_ge w.anchor q with y|y
  · have eq := push_pull (show w.a+w.d ≤ q from Nat.le_of_lt y)
    have h := p'.tag_le (show π q ≤ w.x by
      apply pull_le_iff.mpr
      exact Nat.le_trans (Nat.le_of_lt u.lt) ((pushMono _ _).monotone p'.right))
    rwa [eq] at h
  rw [pull_gap (Nat.le_of_lt l) y,p'.labels.left _ (Nat.le_refl _)]
  exact p'.old.tags.along w.valid (.inr (p'.old_stem.earlier u l)) (u.live w.valid)

theorem high_end (v : Child B i w.x) (b : Peak A w.last K (μ i)) :
    Round (μ) K plan.K ∧ plan.y = i := by
  have l := p'.end_key v
  have w' := plan.slice.upper (push_order.mpr l) ((w.start (Nat.lt_succ_self _)).mp b.bit)
  rw [← plan.slice.fx] at w'
  obtain ⟨g,t,z,s⟩ := p'.seg.ceiling
  have cap := (plan.slice.ceil.peak (.push w.cut _) plan.top).high w'
  have h : ∀ ⦃k : Addr⦄, k.Valid → k < plan.K → k.map (μ) < K :=
    fun ⦃k⦄ y e => (s y e).trans_le (b.high z).1
  have r : Round (μ) K plan.K := by
    obtain ⟨J,q⟩ := Loc_round (loc b.bit) (pushMono w.a w.d)
    have m : J ≤ plan.K := (q.iff_le (pushMono _ _) (valid plan.top.bit)).mp cap.1
    obtain rfl' := le_antisymm m (le_of_not_gt fun e => (h q.valid e).not_ge q.cap)
    rwa [← rfl']
  refine ⟨r,l.eq_or_lt.resolve_right ?_⟩
  intro e
  obtain ⟨k,f,m⟩ := p'.seg.back_after e b.bit
  exact (h (valid f) (p'.seg.peak.above f e)).not_ge m

theorem top_back (v : Child B i t) (b : Peak A (μ t) K (μ i)) :
    ∃ J, Peak B t J i ∧ Round (μ) K J := by
  rcases p'.right.eq_or_lt with e|e
  · subst t
    rw [push_right w.cut.le] at b
    obtain ⟨r,m⟩ := p'.high_end v b
    exact ⟨_,by rw [← m];exact p'.seg.peak,r⟩
  obtain ⟨J,y,f⟩ := v.path.peak
  have z := p'.seg.peak_at (p'.left.trans_lt v.path.lt) e f
  obtain ⟨a,c'⟩ := z.unique b
  rw [← a,← (pushMono _ _).injective c']
  exact ⟨_,f,.same (pushMono _ _) (valid f.bit)⟩

theorem tag_same (v : Locked A o (μ i) (μ t)) (e : p₀ i = o (μ i)) :
    ∃ J, Peak B t J i ∧ p₀ J.q < p₀ i := by
  obtain ⟨K,z,h⟩ := v.highest
  have y := (p'.seg.branch p'.left p'.right).mp v.child
  obtain ⟨J,b,r⟩ := p'.top_back y z
  refine ⟨_,b,?_⟩
  rw [e]
  have u := touch (root z.bit)
  refine lt_of_le_of_lt ?_ h
  by_cases m : K = J.map (μ)
  · rw [m,Addr.q_map (pos b.bit)]
    exact p'.tag_le (b.root_le.trans p'.before.le)
  have l : w.a ≤ K.q := by
    by_contra! l
    have g := map_left (a:=w.a) (d:=w.d) (valid z.bit) (by rw [Addr.size_eq (pos z.bit)];exact l)
    have r' := Round.same (pushMono w.a w.d) (valid z.bit)
    rw [g] at r'
    exact m (by rw [r.unique r',g])
  rw [(r.at_cut (valid z.bit) m).1,p'.labels.left _ le_rfl]
  exact p'.old.tags.along w.valid ((show Contains A w.a _ from .inr p'.old_stem).earlier
    (.inr u) l) (u.live w.valid)
end PulledInterval

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.PulledInterval.high_end
