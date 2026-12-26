import Arc

/-!
# Effect of inserting a block on the exact ancestor bits

A parent of a new column comes from an old endpoint. Its row-root
may be newly inserted. Project it down and follow the old ancestor
path. This also determines all the multi-edge paths through the gap.
-/
namespace OneY.Normalization
open RootGeometry
set_option autoImplicit false
set_option maxHeartbeats 1400000

def push (a d i : Nat) : Nat := if i < a then i else i+d

def pull (a d i : Nat) : Nat := if i < a then i else max a (i-d)

variable {a d i j q t x : Nat}

theorem push_left (d : Nat) (h : i < a) : push a d i = i := if_pos h
theorem push_right (d : Nat) (h : a ≤ i) : push a d i = i+d := if_neg (Nat.not_lt.mpr h)
@[simp] theorem push_base (a d : Nat) : push a d a = a+d := push_right _ (Nat.le_refl _)
@[simp] theorem push_zero (a i : Nat) : push a 0 i = i := by simp [push]

theorem push_strict (a d : Nat) (h : i < j) : push a d i < push a d j := by
  unfold push; split <;> split <;> omega

theorem push_mono (a d : Nat) (h : i ≤ j) : push a d i ≤ push a d j := by
  unfold push; split <;> split <;> omega

theorem pull_mono (a d : Nat) (h : i ≤ j) : pull a d i ≤ pull a d j := by
  unfold pull; split <;> split <;> omega

theorem pull_gap (l : a ≤ i) (r : i ≤ a+d) : pull a d i = a := by
  unfold pull; split <;> omega

theorem pull_left (d : Nat) (l : i ≤ a) : pull a d i = i := by
  unfold pull; split <;> omega

@[simp] theorem pull_push (a d i : Nat) : pull a d (push a d i) = i := by
  unfold push; split <;> unfold pull <;> split <;> omega

theorem push_pull (h : a+d ≤ i) : push a d (pull a d i) = i := by
  unfold pull; split <;> unfold push <;> split <;> omega

theorem pull_le_iff : pull a d i ≤ j ↔ i ≤ push a d j := by
  unfold pull push; split <;> split <;> omega

structure Band (A B : RowMountain) (a d x : Nat) : Prop where
  earlier : ∀ {q i j}, j < a → (Arc B q i j ↔ Arc A q i j)
  anchor : ∀ {q i}, i < a → (Arc B q i (a+d) ↔ Arc A q i a)
  lift : ∀ {q i j}, a < j → j ≤ x → Arc A q i j →
    Link B (push a d q) (push a d i) (push a d j)
  source : ∀ {r p j}, a < j → j ≤ x → (B.row r).parent (push a d j) = some p →
    ∃ v, p = push a d v ∧ Link A (pull a d (B.rootAt r (push a d j))) v j

namespace Band
variable {A B : RowMountain}

theorem lift_arc (b : Band A B a d x) (hj : j ≤ x) (arc : Arc A q i j) :
    Arc B (push a d q) (push a d i) (push a d j) := by
  have hi := arc.lt
  have hq := arc.le
  rcases Nat.lt_trichotomy j a with l|rfl|l
  · rw [push_left _ l,push_left _ (by omega : i < a),push_left _ (by omega : q < a)]
    exact (b.earlier l).mpr arc
  · rw [push_base,push_left _ hi,push_left _ (by omega : q < j)]
    exact (b.anchor hi).mpr arc
  · exact (b.lift l hj arc).exact_row (b.lift l hj arc.self)

theorem pull_link (b : Band A B a d x) (hj : j ≤ x) (p : Link B q (push a d i) (push a d j)) :
    Link A (pull a d q) i j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have ij : i < j := Nat.lt_of_not_ge (fun e => Nat.not_le.mpr p.lt (push_mono a d e))
    obtain ⟨r,h,g⟩ := p
    by_cases l : j ≤ a
    · have il : i < a := by omega
      rw [push_left _ il] at h
      have base : Arc B (B.rootAt r (push a d j)) i (push a d j) := ⟨r,h,rfl⟩
      have fin : Arc A (B.rootAt r (push a d j)) i j := by
        rcases Nat.eq_or_lt_of_le l with rfl|lt
        · rw [push_base] at base ⊢
          exact (b.anchor il).mp base
        · rw [push_left _ lt] at base ⊢
          exact (b.earlier lt).mp base
      rw [pull_left d (Nat.le_trans g (Nat.le_trans base.le (Nat.le_of_lt il)))]
      exact fin.link.mono g
    obtain ⟨w,hw⟩ := B.parent_exists _ _ (height_from_ancestor h)
    obtain ⟨v,hv,src⟩ := b.source (Nat.lt_of_not_ge l) hj hw
    subst w
    have edge := src.mono (pull_mono a d g)
    rcases before_parent h hw with eq | a'
    · have e := congrArg (pull a d) eq
      rw [pull_push,pull_push] at e
      exact e.symm ▸ edge
    · rw [B.rootAt_of_parent hw] at g
      exact (ih v src.lt (Nat.le_trans (Nat.le_of_lt src.lt) hj) ⟨r,a',g⟩).trans edge

theorem image (b : Band A B a d x) (hj : j ≤ x) :
    Arc B (push a d q) (push a d i) (push a d j) ↔ Arc A q i j := by
  refine ⟨?_,b.lift_arc hj⟩
  intro h
  have p := b.pull_link hj h.link
  have g := b.pull_link hj h.self.link
  rw [pull_push] at p g
  exact p.exact_row g

theorem down_middle (b : Band A B a d x) (hi : a ≤ i) (hz : i < a+d)
    (l : a < j) (hj : j ≤ x) (p : Arc B q i (push a d j)) :
    Arc B q i (a+d) ∧ Link A (pull a d q) a j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨r,h,g⟩ := p
    obtain ⟨w,hw⟩ := B.parent_exists _ _ (height_from_ancestor h)
    obtain ⟨v,hv,src⟩ := b.source l hj hw
    subst w
    rw [g] at src
    rcases before_parent h hw with eq | a'
    · unfold push at eq; split at eq <;> omega
    have l' : a ≤ v := by
      have := a'.lt
      unfold push at this; split at this <;> omega
    have r' : Arc B q i (push a d v) :=
      ⟨_,a',(B.rootAt_of_parent hw).symm.trans g⟩
    rcases Nat.eq_or_lt_of_le l' with eq|lt
    · subst v
      rw [push_base] at r'
      exact ⟨r',src⟩
    · obtain ⟨left,right⟩ := ih v src.lt lt (Nat.le_trans (Nat.le_of_lt src.lt) hj) r'
      exact ⟨left,right.trans src⟩

theorem middle (b : Band A B a d x) (hi : a ≤ i) (hz : i < a+d)
    (l : a < j) (hj : j ≤ x) :
    Arc B q i (push a d j) ↔ Arc B q i (a+d) ∧ Arc A (pull a d q) a j := by
  constructor
  · intro h
    obtain ⟨left,right⟩ := b.down_middle hi hz l hj h
    refine ⟨left,right.toArc ?_⟩
    rcases Nat.lt_or_ge q a with l'|l'
    · rw [pull_left d (Nat.le_of_lt l')]
      exact .inr ((b.anchor l').mp left.self)
    · exact .inl (pull_gap l' (Nat.le_trans left.le (Nat.le_of_lt hz)))
  · rintro ⟨left,right⟩
    have h := b.lift_arc hj right
    rw [push_base] at h
    have lq : q ≤ push a d (pull a d q) := pull_le_iff.mp (Nat.le_refl _)
    exact left.trans (h.rise left.self lq)

theorem extra_row (b : Band A B a d x) (lo : a ≤ q) (hi : q < a+d)
    (l : a < j) (hj : j ≤ x) :
    Arc B q (push a d i) (push a d j) ↔ Arc B q q (a+d) ∧ Arc A a i j := by
  constructor
  · intro h
    obtain ⟨p,g⟩ := (b.middle lo hi l hj).mp h.self
    have e := b.pull_link hj h.link
    rw [pull_gap lo (Nat.le_of_lt hi)] at e g
    exact ⟨p,e.exact_row g.link⟩
  · rintro ⟨p,g⟩
    have h := b.lift_arc hj g
    rw [push_base] at h
    exact h.lower p

end Band
end OneY.Normalization
