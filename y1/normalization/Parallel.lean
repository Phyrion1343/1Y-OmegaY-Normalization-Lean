import Isolated

/-! # Synchronous virtual copies with a column-wise comparison -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V U : Table} {f g : Nat → Nat} {x y i j k q : Nat}

def Increasing (f : Nat → Nat) := ∀ ⦃i j⦄, i < j → f i < f j

theorem Increasing.le (h : Increasing f) (a : i ≤ j) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le a with rfl|e
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h e)

def MapsAt (A B : Table) (f : Nat → Nat) (x : Nat) :=
  ∀ ⦃k q i⦄, A k q i x → B k (f q) (f i) (f x)

/-- Two possibly different shifts of corresponding source and target
intervals. The map on their images commutes with push and pull. -/
structure Parallel (f g : Nat → Nat) (x y : Nat) : Prop where
  valid : y < x
  src : Increasing f
  dst : Increasing g
  old : ∀ {i}, i ≤ x → g i = f i
  moved : ∀ i, g (push y (x-y) i) = push (f y) (f x-f y) (f i)
  back : ∀ i, pull (f y) (f x-f y) (g i) = f (pull y (x-y) i)

theorem parallel_exists (h : Increasing f) (v : y < x) :
    ∃ g, Parallel f g x y := by
  let g := fun i => if i < x then f i else f (pull y (x-y) i) + (f x-f y)
  have u := h v
  have a : ∀ {i}, i ≤ x → g i = f i := by
    intro i l
    rcases Nat.eq_or_lt_of_le l with e|e
    · subst i; unfold g
      rw [if_neg (Nat.lt_irrefl _),pull_gap (Nat.le_of_lt v) (by omega : x ≤ y+(x-y))]
      omega
    · exact if_pos e
  have z : ∀ i, g (push y (x-y) i) = push (f y) (f x-f y) (f i) := by
    intro i
    rcases Nat.lt_or_ge i y with l|l
    · rw [push_left _ l,push_left _ (h l),a (by omega)]
    · have b : ¬ push y (x-y) i < x := by rw [push_right _ l];omega
      unfold g
      rw [if_neg b,pull_push,push_right _ (h.le l)]
  have b : ∀ {i}, x ≤ i → y ≤ pull y (x-y) i := by
    intro i t; unfold pull;split <;> omega
  have r : ∀ {i}, x ≤ i → pull (f y) (f x-f y) (g i) = f (pull y (x-y) i) := by
    intro i t
    have h' := z (pull y (x-y) i)
    rw [push_pull (by omega : y+(x-y) ≤ i)] at h'
    rw [h',pull_push]
  refine ⟨g,v,h,?_,a,z,?_⟩
  · intro i j e
    rcases Nat.lt_or_ge j x with t|t
    · rw [a (by omega : i ≤ x),a (by omega : j ≤ x)]; exact h e
    have v' := h.le (b t)
    rcases Nat.lt_or_ge i x with s|s
    · rw [a (Nat.le_of_lt s)]
      have w := h s
      unfold g;rw [if_neg (Nat.not_lt.mpr t)];omega
    have ii : pull y (x-y) i < pull y (x-y) j := by unfold pull;split <;> split <;> omega
    unfold g; rw [if_neg (Nat.not_lt.mpr s),if_neg (Nat.not_lt.mpr t)]
    exact Nat.add_lt_add_right (h ii) _
  · intro i
    rcases Nat.lt_or_ge i x with t|t
    · rw [a (Nat.le_of_lt t)]
      rcases Nat.lt_or_ge i y with s|s
      · rw [pull_left _ (Nat.le_of_lt s),pull_left _ (Nat.le_of_lt (h s))]
      · have := h t
        rw [pull_gap s (by omega : i ≤ y+(x-y)),pull_gap (h.le s) (by omega)]
    · exact r t

namespace Parallel

local notation "S" => Stretch.shift y (x-y)
local notation "T" => Stretch.shift (f y) (f x-f y)

theorem up (h : Parallel f g x y) (i : Nat) : g ((S).up i) = (T).up (f i) := h.moved _
theorem dn (h : Parallel f g x y) (i : Nat) : (T).dn (g i) = f ((S).dn i) := h.back _

theorem old_map (h : Parallel f g x y) (l : j ≤ x) (a : MapsAt A B f j) :
    MapsAt A B g j := by
  intro k q i b
  have t := lt b
  have e := le b
  rw [h.old l,h.old (by omega : i ≤ x),h.old (by omega : q ≤ x)]
  exact a b

theorem stop (h : Parallel f g x y) (a : MapsAt V U g x) (t : Stop V (S) k q i) :
    Stop U (T) k (g q) (g i) := by
  unfold Stop
  rw [h.dn,← h.up]
  rcases t with e|e
  · exact .inl (congrArg g e)
  have u := lt e
  have z : (S).up ((S).dn i) = x := by
    change i < push y (x-y) (pull y (x-y) i) at u
    change push y (x-y) (pull y (x-y) i) = x
    have := h.valid
    rcases Nat.lt_or_ge i y with v|v
    · rw [pull_left _ (Nat.le_of_lt v),push_left _ v] at u; omega
    by_cases w : i ≤ y+(x-y)
    · rw [pull_gap v w,push_base];omega
    · rw [push_pull (by omega : y+(x-y) ≤ i)] at u;omega
  rw [z] at e ⊢
  exact .inr (a e)

theorem bit (h : Parallel f g x y) (a : MapsAt V U g x)
    (b : Slide A V y (x-y) (x+1)) (c : Slide B U (f y) (f x-f y) (f x+1))
    (l : y < j) (t : j ≤ x) (e : V k q i ((S).up j))
    (u : B k (f ((S).dn q)) (f ((S).dn i)) (f j)) :
    U k (g q) (g i) (g ((S).up j)) := by
  have ad := ((b (Nat.lt_succ_of_le t) (Stretch.shift_thin l _ (lt e))).mp e).1
  rw [h.up]
  apply (c (Nat.lt_succ_of_le (h.src.le t)) (by rw [h.dn];exact lt u)).mpr
  rw [h.dn,h.dn]
  exact ⟨⟨h.stop a ad.1,h.stop a ad.2⟩,u⟩

end Parallel

end OneY.Normalization.Table
