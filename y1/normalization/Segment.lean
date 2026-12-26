import TailTags

/-! # The projected prefix as a segment between two tables -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

/-- The part of an edit that ends at the projected column. The
following columns have no ancestors strictly inside this segment. -/
structure Segment (A B : Table) (a L x K r y : Nat) : Prop where
  original : Ordered A
  valid : Ordered B
  pre : Same B A x
  peak : Peak B x K r y
  prior : Slide B A a L x
  stem : Touch A a (a+L)
  target : Touch A (a+L) (x+L)
  root : Touch B a x
  at_peak : a < y → Touch A (push a L y) (x+L)
  ceiling : ∃ q t, A K q t (x+L) ∧ (a < r → q = push a L r)
  exact_after : ∀ ⦃k q i⦄, y < i → B k q i x → A k (push a L q) (push a L i) (x+L)
  back_after : ∀ ⦃k q i⦄, y < i → A k q (push a L i) (x+L) → B k (pull a L q) i x
  stops : ∀ ⦃i⦄, a < i → i ≤ x → LastIn B i x
  clear : ∀ ⦃i k q⦄, a < i → Passed B i k q x

theorem Plan.proj_root {w : Gate A} (p : Plan w) : Touch p.F w.a w.x := by
  have t := w.clash.old p.active
  obtain ⟨i,l,h⟩ := p.higher.promote p.same.symm t
  rcases Nat.eq_or_lt_of_le l with e|e
  · rwa [e]
  exact ((w.clash.ordered.interval t e (Nat.le_of_lt h.lt)).change p.same h.lt).trans h

theorem Plan.segment {w : Gate A} (p : Plan w)
    (h : Shortest A w.a w.m w.last) (v : Ordered B)
    (t : Same B p.F (w.x+1)) (c : ∀ ⦃i⦄, w.a < i → i ≤ w.x → LastIn B i w.x) :
    Segment A B w.a w.d w.x p.K p.r p.y := by
  refine ⟨w.valid,v,(t.restrict (Nat.le_succ _)).trans p.prev,
    p.top.change t (Nat.lt_succ_self _),?_,w.pressing p.active,w.final p.active,
    p.proj_root.change t (Nat.lt_succ_self _),?_,?_,?_,?_,c,?_⟩
  · apply (p.slice.slide.congr (t.symm.restrict (Nat.le_succ _))).same w.start.symm
    intro j l
    change push _ _ _ < w.last+1
    unfold push Gate.last;split <;> omega
  · intro l
    rcases p.slice.hit (fun e => False.elim (Nat.ne_of_gt l e)) with z|⟨_,_,z⟩ <;>
      exact touch ((w.start (Nat.lt_succ_self _)).mpr z)
  · by_cases z : p.Low
    · exact ⟨_,_,z.left_bit,fun l => False.elim (Nat.not_le_of_lt l (le z.link))⟩
    rcases p.slice.hit (fun t y => z ⟨t,y⟩) with q|⟨q,_,b⟩
    · exact ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr q,fun _ => rfl⟩
    exact ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr b,fun l => by omega⟩
  · intro k q i l e
    exact (w.start (Nat.lt_succ_self _)).mpr (p.slice.image (Nat.le_of_lt l)
      ((p.top.right_iff (Nat.le_of_lt l)).mpr ⟨(t (Nat.lt_succ_self _)).mp e,by omega⟩))
  · intro k q i l e
    have y := p.slice.upper (push_mono w.a w.d (Nat.le_of_lt l)) ((w.start (Nat.lt_succ_self _)).mp e)
    rw [← p.slice.fx] at y
    exact (t (Nat.lt_succ_self _)).mpr (p.slice.ceil.at_image (Nat.lt_succ_self _) y)
  intro i k q l
  apply Passed.change _ t
  intro r d j f _ _ b
  exact p.clean h (by omega) (fun y => by omega) b

namespace Segment
variable (v' : Segment A B a L x K r y)
include v'
local notation "μ" => push a L

theorem cut : a < x := v'.root.lt

theorem end_path (l : a ≤ i) : Touch A (μ i) (x+L) ↔ Touch B i x := by
  rcases Nat.eq_or_lt_of_le l with l|l
  · subst i;rw [push_base];exact iff_of_true v'.target v'.root
  rcases Nat.lt_trichotomy i y with p|p|p
  · have t := v'.at_peak (Nat.lt_trans l p)
    have g := touch v'.peak.bit
    exact ⟨fun e => ((v'.prior.path v'.peak.left).mp (e.earlier t (push_strict _ _ p))).trans g,
      fun e => ((v'.prior.path v'.peak.left).mpr (e.earlier g p)).trans t⟩
  · subst i;exact iff_of_true (v'.at_peak l) (touch v'.peak.bit)
  exact ⟨fun ⟨_,_,e⟩ => touch (v'.back_after p e),fun ⟨_,_,e⟩ => touch (v'.exact_after p e)⟩

theorem path (l : a ≤ i) (u : t ≤ x) : Touch A (μ i) (μ t) ↔ Touch B i t := by
  rcases Nat.eq_or_lt_of_le u with t'|t'
  · subst t;rw [push_right _ (Nat.le_of_lt v'.cut)];exact v'.end_path l
  exact v'.prior.path t'

theorem branch (l : a ≤ i) (u : t ≤ x) : Child A (μ i) (μ t) ↔ Child B i t := by
  constructor
  · exact fun c => ⟨(v'.path l u).mp c.path,
      fun g b => c.last (push_strict _ _ g) ((v'.path (Nat.le_trans l (Nat.le_of_lt g)) u).mpr b)⟩
  intro c
  refine ⟨(v'.path l u).mpr c.path,?_⟩
  intro b t' h
  obtain ⟨b,rfl⟩ := push_onto L l (Nat.le_of_lt t')
  have e := push_less.mp t'
  exact c.last e ((v'.path (Nat.le_trans l (Nat.le_of_lt e)) u).mp h)

theorem end_edge (u : y < j) (h : Edge B j x k d) :
    Edge A (μ j) (x+L) k (μ d) := by
  exact ⟨v'.exact_after u h.bit,fun ⦃_ _⦄ b =>
    (h.high (v'.back_after u b)).imp_right (fun e => ⟨e.1,pull_le_iff.mp e.2⟩)⟩

theorem inside (l : a < i) (u : i ≤ x) (v : Touch B i j) : j ≤ x :=
  (v'.stops l u).ends u v'.valid (.inr v)

theorem live (l : a ≤ i) (u : i < x) : Live A (μ i) ↔ Live B i := by
  unfold Live;rw [← push_succ l,v'.path l u]

theorem last (l : a < i) (w : i ≤ t) (u : t ≤ x)
    (b : LastIn A (μ i) (μ t)) : LastIn B i t := by
  rcases Nat.eq_or_lt_of_le u with u|u
  · subst t;exact v'.stops l w
  intro z
  have h := (v'.path (Nat.le_of_lt l) u).mpr z
  rw [push_succ (by omega : a ≤ t)] at h
  exact b h

theorem peak_at (l : a < t) (u : t < x) (p : Peak B t k q j) :
    Peak A (μ t) k (μ q) (μ j) :=
  (v'.prior.restrict u).peak (Stretch.shift_thin l _) p

theorem top_at (l : a < t) (u : t < x) (b : Top A (μ t) k (μ q)) (v : Touch B i t) :
    Top B t k q := by
  obtain ⟨K',r',y',e⟩ := v.peak
  obtain ⟨_,h⟩ := b
  obtain ⟨eq,f,_⟩ := (v'.peak_at l u e).unique h
  rw [← eq,← (push_inj _ _).mp f]
  exact ⟨_,e⟩

theorem top_end (l : a ≤ d) (e : B k d j x) (v : Top A (x+L) k (μ d)) :
    Top B x k d := by
  obtain ⟨_,h⟩ := v
  obtain ⟨q,i,b,w⟩ := v'.ceiling
  have g := h.high b
  have u := v'.peak.high e
  have z : k = K := by omega
  have m : d = r := by
    by_contra f
    have e' := g.2.1 z.symm
    rw [w (by omega)] at e'
    exact Nat.not_le_of_lt (by omega) (push_order.mp e')
  rw [z,m];exact ⟨_,v'.peak⟩
end Segment

end OneY.Normalization.Table
