import ScaleProjected

/-!
The only lost selected child is a terminal peak. At degree zero it has a strictly smaller root origin.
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

theorem end_key (v : Child B i w.x) : plan.y ≤ i :=
  Nat.le_of_not_lt (fun u => v.last u (touch p'.seg.peak.bit))

theorem not_low (e : plan.y = i) (v : Strong B i h w.x) : ¬plan.Low := by
  have y := p'.seg.peak
  rw [e] at y
  intro z
  have b := z.link
  have t := e.symm.trans z.1
  rw [← t] at b
  exact p'.exclude t b (y.edge.strong v)

theorem right_stop (u : p₀ w.a < p₀ i) (g' : Contains B j i)
    (q : p₀ j = p₀ i) : LastIn B j w.x := by
  have p := g'.le.trans (Nat.le_of_lt p'.before)
  apply p'.seg.stops _ p
  by_contra l
  have c' := g'.earlier p'.stem (Nat.le_of_not_lt l)
  have y := p'.new.tags.along p'.new.ord c' (p'.seg.root.live p'.new.ord)
  omega

theorem no_lip (e : plan.y = i) (v : Strong B i h w.x)
    (a : plan.y = w.a) : ¬w.X (plan.K.lip w.a) w.a w.anchor := by
  intro f
  have b := (w.start (Nat.lt_succ_of_lt w.axis)).mpr f
  have t := e.symm.trans a
  have y := p'.seg.peak
  rw [e] at y
  rw [← t] at b
  exact p'.exclude t b (Bar.cut_mono (y.edge.strong v) (Addr.lip_le _ _))

theorem discount (p : Peak B w.x K i) (v : Child B i w.x)
    (e : K.q = w.a) (h' : h = .row K) (z : ¬Static B i K) : Locked B p₀ i w.x := by
  have y : (Bar.row K).valid B p₀ n i := by rw [← h'];exact p'.part.valid
  have l : K.q < i := lt_of_not_ge fun q => z (Static.self _ _ (le_antisymm p.root_le q))
  have g := p'.new.lower_root (p'.part.path.live p'.new.ord) (y.1.1.source l) y.2
  refine ⟨v,⟨_,p,g⟩,?_⟩
  rw [e] at g
  exact fun ⦃_⦄ => p'.right_stop g

theorem low_image (v : Child B i w.x) (p : Peak B w.x K i)
    (s : Strong B i h w.x) (b : A K (μ i) w.last) (q : K.q = w.a) (d : K.deg = 0) :
    Strong A (μ i) (h.map (μ)) w.last ∨ Locked B p₀ i w.x := by
  have e := p.edge.strong s
  cases h with
  | base => exact .inl ⟨_,b,trivial⟩
  | row J =>
    change J < K ∨ J = K ∧ ¬Static B i J at e
    rcases e with y|⟨rfl,l⟩
    · have r := round_start (valid p.bit) (pos p.bit) q d w.offset
      exact .inl ⟨_,b,.inl (r.least p'.part.valid.1.1.valid y)⟩
    exact .inr (p'.discount p v q rfl l)

theorem strong_or_lock (v : Child B i w.x) (s : Strong B i h w.x) :
    Strong A (μ i) (h.map (μ)) w.last ∨ Locked B p₀ i w.x := by
  rcases Nat.eq_or_lt_of_le (p'.end_key v) with e|e
  case inr =>
    obtain ⟨k,b,z⟩ := s
    exact .inl ⟨_,p'.seg.exact_after e b,p'.raise_cut z⟩
  have y := p'.seg.peak
  rw [e] at y
  rcases plan.slice.hit (p'.no_lip e s) with b|⟨r,d,_,b⟩
  · rw [e] at b
    exact .inl ⟨_,(w.start (Nat.lt_succ_self _)).mpr b,p'.raise_cut (y.edge.strong s)⟩
  rw [e] at b
  exact p'.low_image v y s ((w.start (Nat.lt_succ_self _)).mpr b) r d

theorem old_or_gain :
    SelectedAt A (μ i) (h.map (μ)) (μ t) ∨ (t = w.x ∧ Locked B p₀ i t) := by
  obtain ⟨b,v,q⟩ := p'.part.path.child
  have a := p'.part.under.at_child p'.new.ord v q.le
  have b' := Nat.lt_of_le_of_lt p'.left v.path.lt
  have y := p'.right
  have g := q.le
  rcases Nat.lt_or_ge b w.x with u|u
  · have z : Contains A (μ b) (μ t) := q.elim (fun e => .inl (congrArg μ e))
      (fun p => .inr ((p'.seg.path (Nat.le_of_lt b') y).mpr p))
    exact .inl ⟨_,p'.earlier_strong u a,z⟩
  have f : b = w.x := by omega
  have e : t = w.x := by omega
  subst b;subst t
  rw [push_right (Nat.le_of_lt w.cut)]
  exact (p'.strong_or_lock v a).imp Strong.under (fun l => ⟨rfl,l⟩)

theorem degree_eq (_l : i ≤ j) (u : j ≤ w.x) :
    degree B i j = degree A (μ i) (μ j) := by
  apply Nat.le_antisymm
  · exact degree.map μ (fun ⦃_⦄ e c' =>
      ⟨(pushMono _ _).monotone e,(p'.seg.branch p'.left (e.trans u)).mpr c'⟩)
      (fun ⦃_ _⦄ _ _ _ _ e => (pushMono _ _).injective e)
  apply degree.map π
  · intro b y f
    obtain ⟨b,rfl⟩ := push_onto w.d p'.left (Nat.le_of_lt f.path.lt)
    have b' := push_order.mp y
    rw [pull_push];exact ⟨b',(p'.seg.branch p'.left (b'.trans u)).mp f⟩
  intro b k _ g _ f e
  obtain ⟨b,rfl⟩ := push_onto w.d p'.left (Nat.le_of_lt g.path.lt)
  obtain ⟨k,rfl⟩ := push_onto w.d p'.left (Nat.le_of_lt f.path.lt)
  rw [pull_push,pull_push] at e
  rw [e]
end PulledInterval

end Table

end OmegaY.Normalization.Scale
