import ScaleShiftPair

/-!
Strengths of bottom edges. A row is static whenever it ends in positive degree, has a self root, or enters the path at exactly its own height.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
def Live (A : Table) (i : Nat) := Touch A i (i+1)
def LastIn (A : Table) (i t : Nat) := ¬ Touch A i (t+1)
def Static (A : Table) (i : Nat) (K : Addr) := K.deg = 0 → ¬TallAt A K.q K i
def Admissible (i : Nat) (K : Addr) := K.q = i → K.deg = 0

structure Edge (A : Table) (i j : Nat) (K : Addr) : Prop where
  bit : A K i j
  high : ∀ ⦃k⦄, A k i j → k ≤ K

theorem Peak.edge (h : Peak A t K i) : Edge A i t K :=
  ⟨h.bit,fun ⦃_⦄ b => (h.high b).1⟩

theorem Peak.change (h : Peak A t K i) (s : Same B A n) (l : t < n) :
    Peak B t K i := h.transport (s l).symm

theorem Edge.change (h : Edge A i t K) (s : Same B A n) (l : t < n) :
    Edge B i t K := ⟨(s l).mpr h.bit,fun ⦃_⦄ b => h.high ((s l).mp b)⟩

theorem Edge.unique (h : Edge A i j K) (v : Edge A i j J) : K = J :=
  le_antisymm (v.high h.bit) (h.high v.bit)

theorem Edge.le (h : Edge A i j K) : K.q ≤ i := Table.le h.bit

theorem row_path (h : Loc A i k) : Contains A k.q i :=
  (Nat.eq_or_lt_of_le h.root).imp_right (fun b => touch (h.source b))

theorem BelowCol.live (h : Touch A i j) (o : Ordered A) : Live A i :=
  o.interval h (Nat.lt_succ_self _) h.lt

theorem Contains.earlier (h : Contains A i t) (g : Contains A j t) (l : i ≤ j) :
    Contains A i j := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · exact .inl e
  rcases g with rfl|g
  · exact h
  exact .inr ((h.to_touch (Nat.lt_trans e g.lt)).earlier g e)

theorem LastIn.leaf (h : LastIn A i t) (l : Contains A i t) : ¬Live A t :=
  fun v => h ((l.trans (.inr v)).to_touch (Nat.lt_succ_of_le l.le))

theorem LastIn.ends (h : LastIn A i t) (l : i ≤ t) (o : Ordered A)
    (v : Contains A i j) : j ≤ t :=
  Nat.le_of_not_lt fun b => h ((o.between v (by omega) b).to_touch (by omega))

theorem Static.self (A : Table) (i : Nat) (l : K.q = i) : Static A i K :=
  fun _ b => l.not_lt b.above

theorem BelowCol.peak (h : Touch A i t) : ∃ K y, Peak A t K y := by
  obtain ⟨_,b⟩ := h
  exact (split_last A t).resolve_left (fun v => v b)

theorem BelowCol.edge (h : Touch A i t) : ∃ K, Edge A i t K := by
  have f : {k | A k i t}.Finite :=
    (A.finite t).subset (fun _ v => ⟨i,v⟩)
  obtain ⟨K,w,s⟩ := max_on f h
  exact ⟨K,w,fun ⦃g⦄ b => s g b⟩

theorem TallAt.of_child (h : TallAt A a K j) (o : Ordered A)
    (c : Child A a i) (v : Contains A i j) :
    ∃ k, A k a i ∧ K < k := by
  obtain ⟨b,k,f,w,t⟩ := h.direct o
  rw [c.unique f v w]; exact ⟨k,t⟩

theorem Static.change (h : Static A i K) (s : Same B A n) (l : i < n) :
    Static B i K := fun b z => h b (z.same s.symm l)

/-- All comparisons starting strictly inside the interval, and those
starting at its left end which have reached the required row. -/
def Passed (A : Table) (i : Nat) (K : Addr) (t : Nat) :=
  ∀ ⦃r d j⦄, i ≤ r → j+d ≤ t → (r = i → A K i (r+d)) → ¬Over A r d j

def Top (A : Table) (t : Nat) (K : Addr) := ∃ y, Peak A t K y

def renew (d i : Nat) : Addr → Addr
  | .sky => .sky
  | .tip P r k => .tip P (if r = d then i else r) k

def Starts (A : Table) (d i : Nat) (J : Addr) :=
  ∀ ⦃b⦄, Child A i b → Live A b → TallAt A i (renew d i J) b

def Faces (A : Table) (d i : Nat) :=
  ∀ ⦃k t⦄, Touch A i t → A k d t → ¬ A k i t →
    LastIn A i t ∧ ∀ ⦃K y⦄, Peak A t K y → y ≤ d

def OldRows (A : Table) (d i : Nat) :=
  ∀ ⦃P j t k⦄, A (Addr.tip P d 0) d i → i ≤ j → Touch A i t → Edge A j t k →
    Addr.tip P d 0 ≤ k → k < Addr.tip P i 0 →
    k = Addr.tip P d 0 ∧
    (¬Edge A d i (Addr.tip P d 0) → LastIn A i t ∧ Top A t (Addr.tip P d 0)) ∧
    (TallAt A j (Addr.tip P d 0) t → ¬Live A t ∧ Top A t (Addr.tip P d 0))

def Shields (A : Table) (d i : Nat) :=
  ∀ ⦃P t⦄, A (Addr.tip P d 0) d i → EndAt A i (Addr.tip P i 0) t →
    Top A t (Addr.tip P i 0) → Passed A i (Addr.tip P i 0) t

structure Mark (A : Table) (d i : Nat) (J : Addr) : Prop where
  parent : Child A d i
  same : Match A d A i d
  label : Edge A d i J
  quiet : Static A d J
  proper : Admissible d J
  grows : Starts A d i J
  face : Faces A d i
  old : OldRows A d i
  shield : Shields A d i

end Table

end OmegaY.Normalization.Scale
