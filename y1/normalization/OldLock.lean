import ExtraLeaf

/-! # Transport of a maximum label along a projection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {w : Gate A}

theorem Plan.proxy_row (p : Plan w) :
    ∃ q j, A p.K q j w.last ∧ pull w.a w.d q = p.r := by
  by_cases b : p.Low
  · exact ⟨_,_,b.left_bit,pull_left _ (le b.link)⟩
  rcases p.slice.hit (fun y z => b ⟨y,z⟩) with v|⟨e,_,v⟩
  · exact ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr v,pull_push _ _ _⟩
  exact ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr v,by rw [e,pull_left _ (Nat.le_refl _)]⟩

variable {plan : Plan w} {h : Bar}

namespace PulledInterval
variable (p' : PulledInterval plan S F B c o p₀ n M L g i h t)
include p'
local notation "μ" => push w.a w.d
local notation "π" => pull w.a w.d

theorem old_stem : Touch A w.a (μ t) := by
  have s := (p'.seg.path (Nat.le_refl _) p'.right).mpr
    ((p'.stem.trans (.inr p'.part.path)).to_touch (Nat.lt_of_le_of_lt p'.left p'.part.lt))
  rw [push_base] at s
  exact p'.seg.stem.trans s

theorem origin_back (u : Touch A q (μ t)) : p₀ (π q) ≤ o q := by
  rcases Nat.lt_trichotomy q w.a with l|l|l
  · rw [pull_left _ (Nat.le_of_lt l),p'.labels.left _ (Nat.le_of_lt l)]
  · subst q;rw [pull_left _ (Nat.le_refl _),p'.labels.left _ (Nat.le_refl _)]
  rcases Nat.lt_or_ge w.anchor q with y|y
  · have eq := push_pull (show w.a+w.d ≤ q from Nat.le_of_lt y)
    have h := p'.tag_le (show π q ≤ w.x by
      apply pull_le_iff.mpr
      exact Nat.le_trans (Nat.le_of_lt u.lt) (push_mono _ _ p'.right))
    rwa [eq] at h
  rw [pull_gap (Nat.le_of_lt l) y,p'.labels.left _ (Nat.le_refl _)]
  exact p'.old.tags.along w.valid (.inr (p'.old_stem.earlier u l)) (u.live w.valid)

theorem high_end (v : Child B i w.x) (b : Peak A w.last K q (μ i)) :
    plan.K = K ∧ plan.r = π q ∧ plan.y = i := by
  have l := p'.end_key v
  have w' := plan.slice.upper (push_mono w.a w.d l) ((w.start (Nat.lt_succ_self _)).mp b.bit)
  rw [← plan.slice.fx] at w'
  have z := plan.top.high (plan.slice.ceil.at_image (Nat.lt_succ_self _) w')
  obtain ⟨r,j,e,k'⟩ := plan.proxy_row
  have f := b.high e
  have h : plan.K = K := by omega
  have g := pull_mono w.a w.d (f.2.1 h)
  change K ≤ plan.K ∧ (K = plan.K → π q ≤ plan.r) ∧
    (K = plan.K → π q = plan.r → i ≤ plan.y) at z
  exact ⟨h,by omega,by omega⟩


theorem top_back (v : Child B i t) (b : Peak A (μ t) K q (μ i)) :
    Peak B t K (π q) i := by
  rcases Nat.eq_or_lt_of_le p'.right with e|e
  · subst t
    rw [push_right _ (Nat.le_of_lt w.cut)] at b
    obtain ⟨y,r,m⟩ := p'.high_end v b
    rw [← y,← r,← m]
    exact p'.seg.peak
  obtain ⟨J,r,y,f⟩ := v.path.peak
  have z := p'.seg.peak_at (Nat.lt_of_le_of_lt p'.left v.path.lt) e f
  obtain ⟨a,b',c'⟩ := z.unique b
  rw [← a,← b',pull_push,← (push_inj _ _).mp c']
  exact f

theorem tag_same (v : Locked A o (μ i) (μ t)) (e : p₀ i = o (μ i)) :
    ∃ K r, Peak B t K r i ∧ p₀ r < p₀ i := by
  obtain ⟨_,_,z,h⟩ := v.highest
  have y := (p'.seg.branch p'.left p'.right).mp v.child
  exact ⟨_,_,p'.top_back y z,by rw [e];exact Nat.lt_of_le_of_lt (p'.origin_back (touch (root z.bit))) h⟩
end PulledInterval

end OneY.Normalization.Table
