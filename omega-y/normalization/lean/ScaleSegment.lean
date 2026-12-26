import ScaleTailTags

/-!
The projected segment and the two-sided constraints on the last column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w L : Nat}
  {K J H P k l : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
/-- Interior columns have no children strictly past the projected segment. -/
structure Segment (A B : Table) (a L x : Nat) (K : Addr) (y : Nat) : Prop where
  original : Ordered A
  valid : Ordered B
  pre : Same B A x
  peak : Peak B x K y
  prior : Slide B A a L x
  stem : Touch A a (a+L)
  target : Touch A (a+L) (x+L)
  root : Touch B a x
  peak_row : a < y → Edge A (push a L y) (x+L) (K.map (push a L)) ∨
    (K.q = a ∧ K.deg = 0 ∧ A K (push a L y) (x+L))
  ceiling : ∃ g t, A g t (x+L) ∧ ∀ ⦃k : Addr⦄, k.Valid → k < K → k.map (push a L) < g
  exact_after : ∀ ⦃k i⦄, y < i → B k i x → A (k.map (push a L)) (push a L i) (x+L)
  back_after : ∀ ⦃k i⦄, y < i → A k (push a L i) (x+L) → ∃ g, B g i x ∧ k ≤ g.map (push a L)
  stops : ∀ ⦃i⦄, a < i → i ≤ x → LastIn B i x
  clear : ∀ ⦃i k⦄, a < i → Passed B i k x

theorem Plan.proj_root {w : Gate A} (p : Plan w) : Touch p.F w.a w.x := by
  have t := w.clash.old p.active
  obtain ⟨i,l,h⟩ := p.higher.promote p.same.symm t
  rcases Nat.eq_or_lt_of_le l with e|e
  · rwa [e]
  exact ((w.clash.ordered.interval t e (Nat.le_of_lt h.lt)).change p.same h.lt).trans h

theorem Plan.segment {w : Gate A} (p : Plan w)
    (h : Shortest A w.a w.m w.last) (v : Ordered B)
    (t : Same B p.F (w.x+1)) (c : ∀ ⦃i⦄, w.a < i → i ≤ w.x → LastIn B i w.x) :
    Segment A B w.a w.d w.x p.K p.y := by
  refine ⟨w.valid,v,(t.restrict (Nat.le_succ _)).trans p.prev,
    p.top.change t (Nat.lt_succ_self _),?_,w.pressing p.active,w.final p.active,
    p.proj_root.change t (Nat.lt_succ_self _),?_,?_,?_,?_,c,?_⟩
  · apply (p.slice.slide.source (t.restrict (Nat.le_succ _))).target w.start.symm
    intro j l
    unfold push Gate.last;split <;> omega
  · intro l
    rcases p.slice.hit (fun e => False.elim (Nat.ne_of_gt l e)) with z|⟨q,m,_,z⟩
    · refine .inl ⟨(w.start (Nat.lt_succ_self _)).mpr z,?_⟩
      intro k b
      have m := p.slice.upper le_rfl ((w.start (Nat.lt_succ_self _)).mp b)
      rw [← p.slice.fx] at m
      exact ((p.slice.ceil.peak (.push w.cut _) p.top).high m).1
    exact .inr ⟨q,m,(w.start (Nat.lt_succ_self _)).mpr z⟩
  · rcases p.slice.classify with (q|⟨e,h,_,q⟩)|⟨e,_,b,_⟩
    · exact ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr q,fun ⦃_⦄ _ z => shiftMono _ _ z⟩
    · exact ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr q,fun ⦃_⦄ k z =>
        (round_start (valid p.top.bit) (pos p.top.bit) e h w.offset).least k z⟩
    exact ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr b,fun ⦃_⦄ k z =>
      Addr.old_below (valid p.top.bit) k (p.top.root_le.trans_eq e) (pos p.top.bit) z⟩
  · intro k i l e
    have s := (t (Nat.lt_succ_self _)).mp e
    exact (w.start (Nat.lt_succ_self _)).mpr (p.slice.image l.le
      ((p.top.right_iff l.le).mpr ⟨s,p.top.above s l⟩))
  · intro k i l e
    have y := p.slice.upper (p.slice.ceil.strict.monotone l.le) ((w.start (Nat.lt_succ_self _)).mp e)
    rw [← p.slice.fx] at y
    obtain ⟨g,u,z⟩ := p.slice.ceil.at_image (Nat.lt_succ_self _) y
    exact ⟨g,(t (Nat.lt_succ_self _)).mpr u,z⟩
  intro i k l
  apply Passed.change _ t
  intro r d j f u _ b
  exact p.clean h (by omega) (fun y => by omega) b
namespace Segment
variable (v' : Segment A B a L x K y)
include v'
local notation "μ" => push a L
theorem at_peak (l : a < y) : Touch A (μ y) (x+L) := by
  rcases v'.peak_row l with ⟨b,_⟩|⟨_,_,b⟩
  · exact touch b
  exact touch b

theorem cut : a < x := v'.root.lt

theorem end_path (l : a ≤ i) : Touch A (μ i) (x+L) ↔ Touch B i x := by
  rcases Nat.eq_or_lt_of_le l with l|l
  · subst i;rw [push_at];exact iff_of_true v'.target v'.root
  rcases Nat.lt_trichotomy i y with p|p|p
  · have t := v'.at_peak (Nat.lt_trans l p)
    have g := touch v'.peak.bit
    exact ⟨fun e => ((v'.prior.path v'.peak.left).mp (e.earlier t (push_strict _ _ p))).trans g,
      fun e => ((v'.prior.path v'.peak.left).mpr (e.earlier g p)).trans t⟩
  · subst i;exact iff_of_true (v'.at_peak l) (touch v'.peak.bit)
  exact ⟨fun ⟨_,e⟩ => (v'.back_after p e).elim (fun _ h => touch h.1),fun ⟨_,e⟩ => touch (v'.exact_after p e)⟩

theorem path (l : a ≤ i) (u : t ≤ x) : Touch A (μ i) (μ t) ↔ Touch B i t := by
  rcases Nat.eq_or_lt_of_le u with t'|t'
  · subst t;rw [push_right (Nat.le_of_lt v'.cut)];exact v'.end_path l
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

theorem end_edge (u : y < j) (h : Edge B j x k) :
    Edge A (μ j) (x+L) (k.map (μ)) := by
  refine ⟨v'.exact_after u h.bit,?_⟩
  intro g b
  obtain ⟨m,v,z⟩ := v'.back_after u b
  exact z.trans ((shiftMono _ _).monotone (h.high v))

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

theorem peak_at (l : a < t) (u : t < x) (p : Peak B t k j) :
    Peak A (μ t) (k.map (μ)) (μ j) :=
  (v'.prior.restrict u).peak (Single.push l _) p

theorem top_at (l : a < t) (u : t < x) (b : Top A (μ t) (k.map (μ))) (v : Touch B i t) :
    Top B t k := by
  obtain ⟨K',y',e⟩ := v.peak
  obtain ⟨_,h⟩ := b
  obtain ⟨eq,_⟩ := (v'.peak_at l u e).unique h
  rw [← (shiftMono a L).injective eq]
  exact ⟨_,e⟩

theorem top_end (e : B k j x) (v : Top A (x+L) (k.map (μ))) :
    Top B x k := by
  obtain ⟨_,h⟩ := v
  obtain ⟨g,i,b,w⟩ := v'.ceiling
  rcases (v'.peak.high e).1.eq_or_lt with rfl|l
  · exact ⟨_,v'.peak⟩
  exact ((w (Table.valid e) l).not_ge (h.high b).1).elim
end Segment

end Table

end OmegaY.Normalization.Scale
