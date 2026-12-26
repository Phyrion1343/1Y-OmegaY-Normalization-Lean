import Projected

/-! # A child gained by rounding must be a locked terminal leaf -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {w : Gate A} {plan : Plan w} {h : Bar}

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

theorem discount (p : Peak B w.x K w.a i) (v : Child B i w.x)
    (h' : h = .row K w.a) (z : HighAt B w.a K i) : Locked B p₀ i w.x := by
  have y : (Bar.row K w.a).valid B p₀ n i := by rw [← h'];exact p'.part.valid
  have g := p'.new.lower_root y (p'.part.path.live p'.new.ord) z.above
  exact ⟨v,⟨_,_,p,g⟩,fun ⦃_⦄ => p'.right_stop g⟩

theorem low_image (v : Child B i w.x) (p : Peak B w.x K w.a i)
    (s : Strong B i h w.x) (b : A K w.a (μ i) w.last) :
    Strong A (μ i) (h.map μ) w.last ∨ Locked B p₀ i w.x := by
  have e := p.edge.strong s
  cases h with
  | base => exact .inl ⟨_,_,b,trivial⟩
  | row J r =>
    change J < K ∨ J = K ∧ (r < w.a ∨ r = w.a ∧ HighAt B r J i) at e
    rcases e with y|⟨rfl,f|⟨rfl,l⟩⟩
    · exact .inl ⟨_,_,b,.inl y⟩
    · exact .inl ⟨_,_,b,.inr ⟨rfl,.inl (by rw [push_left _ f];exact f)⟩⟩
    exact .inr (p'.discount p v rfl l)


theorem strong_or_lock (v : Child B i w.x) (s : Strong B i h w.x) :
    Strong A (μ i) (h.map μ) w.last ∨ Locked B p₀ i w.x := by
  rcases Nat.eq_or_lt_of_le (p'.end_key v) with e|e
  case inr =>
    obtain ⟨k,q,b,z⟩ := s
    exact .inl ⟨_,_,p'.seg.exact_after e b,p'.raise_cut z⟩
  have y := p'.seg.peak
  rw [e] at y
  rcases plan.slice.hit (fun f g => p'.not_low e s ⟨f,g⟩) with b|⟨r,_,b⟩
  · rw [e] at b
    exact .inl ⟨_,_,(w.start (Nat.lt_succ_self _)).mpr b,p'.raise_cut (y.edge.strong s)⟩
  rw [r] at y
  rw [e] at b
  exact p'.low_image v y s ((w.start (Nat.lt_succ_self _)).mpr b)

theorem old_or_gain :
    SelectedAt A (μ i) (h.map μ) (μ t) ∨ (t = w.x ∧ Locked B p₀ i t) := by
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
  rw [push_right _ (Nat.le_of_lt w.cut)]
  exact (p'.strong_or_lock v a).imp Strong.under (fun l => ⟨rfl,l⟩)

theorem degree_eq (_l : i ≤ j) (u : j ≤ w.x) :
    degree B i j = degree A (μ i) (μ j) := by
  apply Nat.le_antisymm
  · exact degree.map μ (fun ⦃_⦄ e c' =>
      ⟨push_mono _ _ e,(p'.seg.branch p'.left (e.trans u)).mpr c'⟩)
      (fun ⦃_ _⦄ _ _ _ _ e => (push_inj _ _).mp e)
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

end OneY.Normalization.Table
