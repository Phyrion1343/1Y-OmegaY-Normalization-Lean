import Strength

/-! # Rows inherited across marked parent edges -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem TallAt.lower_key (h : TallAt A i J r t) (e : K < J ∨ K = J ∧ q ≤ r) :
    TallAt A i K q t := by
  obtain ⟨_,_,_,b,v,z⟩ := h
  exact ⟨_,_,_,b,by omega,z⟩

theorem Child.near (h : Child A d i) (o : Ordered A) (l : d < q) (z : q < i)
    (b : Touch A q t) (w : i ≤ t) : False :=
  h.last l (o.interval b z w)

theorem Child.no_root (h : Child A d i) (o : Ordered A) (b : A k q j t)
    (w : i ≤ t) : q ≤ d ∨ i ≤ q := by
  by_cases v : d < q ∧ q < i
  · exact False.elim (h.near o v.1 v.2 (touch (root b)) w)
  omega

theorem Child.no_gap (h : Child A d i) (o : Ordered A) (l : i ≤ j)
    (b : A k d j t) (r : RowAt A j k i) (u : ¬ A k i j t) : Edge A j t k d := by
  refine ⟨b,?_⟩
  intro K q e
  have g := h.no_root o e (Nat.le_trans l (Nat.le_of_lt (lt b)))
  by_cases p : k < K ∨ k = K ∧ i ≤ q
  · exact False.elim (u (r.down e p))
  omega

theorem RowAt.pred (b : A k d d i)
    (r : RowAt A j k i) : RowAt A j k d := by
  rcases r with rfl|r
  · exact .inr b
  exact .inr (trans b (refine r b))

theorem Faces.direct (h : Faces A d i) (v : Touch A i t) (e : Live A t)
    (b : A k q d t) : A k q i t :=
  Classical.byContradiction fun g => (h v b g).1.leaf (.inr v) e

theorem Mark.level (h : Mark A d i J r) (b : A k d d i) :
    k < J ∨ k = J ∧ r = d := by
  have := le h.label.bit;have := h.label.high b;omega

theorem Mark.at_renew (h : Mark A d i J r) (b : A k d d i) :
    k < J ∨ k = J ∧ i ≤ renew d i r := by
  rcases h.level b with l|⟨l,v⟩
  · exact .inl l
  exact .inr ⟨l,by simp [renew,v]⟩

theorem Starts.tall (h : Starts A d i J r) (o : Ordered A) (z : Touch A i t)
    (v : Live A t) : TallAt A i J (renew d i r) t := by
  obtain ⟨b,c,w⟩ := z.child
  have e : Live A b := by
    rcases w with rfl|w
    · exact v
    exact w.live o
  exact (h c e).trans w

theorem Mark.no_stay (h : Mark A d i J r) (o : Ordered A)
    (w : Touch A i t) (v : Live A t) (b : A k d d i) : ¬ Edge A i t k d := by
  intro e
  have s := (h.grows.tall o w v).lower_key (h.at_renew b)
  exact (h.old b (Nat.le_refl _) w e).2
    (s.lower_key (.inr ⟨rfl,Nat.le_of_lt h.parent.path.lt⟩)) |>.1 v

theorem Mark.request (h : Mark A d i J r) (o : Ordered A)
    (w : Touch A i t) (v : Live A t) (b : A k d d t) : A k i i t := by
  have t' := h.face.direct w v b
  by_contra u
  exact h.no_stay o w v (source t' h.parent.path.lt)
    (h.parent.no_gap o (Nat.le_refl _) t' (.inl rfl) u)

theorem Mark.available (h : Mark A d i J r) (o : Ordered A)
    (w : Contains A i j) (v : Live A j) (b : A k d j t) : RowAt A j k i := by
  rcases w with rfl|w
  · exact .inl rfl
  exact .inr (h.request o w v (source b (Nat.lt_trans h.parent.path.lt w.lt)))

theorem Mark.stuck (h : Mark A d i J r) (o : Ordered A) (l : i ≤ j)
    (b : A k d j t) (w : Touch A i t) (u : ¬A k i j t) : Edge A j t k d :=
  h.parent.no_gap o l b (h.available o ((show Contains A i t from .inr w).earlier (.inr (touch b)) l)
    ((touch b).live o) b) u

theorem Mark.tight (h : Mark A d i J r) (o : Ordered A)
    (w : Touch A i j) (u : A k q d j) :
    k < J ∨ k = J ∧ q ≤ r := h.label.high (h.parent.height o (Nat.le_of_lt w.lt) u)

end OneY.Normalization.Table
