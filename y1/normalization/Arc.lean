import Control

/-!
# A row described by its root, instead of its physical height

Arc M q i j is the positive bit in the row with root q. All visible
bits, not just the highest bit in a cell, are retained. This describes
the same inherited ancestors even when copying inserts reference rows.
-/
namespace OneY.Normalization
open RootGeometry Numeric RootIndexed
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem common_ancestor {F : ParentForest} {i j t} (a : F.Ancestor i t)
    (b : F.Ancestor j t) (l : i < j) : F.Ancestor i j := by
  induction b with
  | direct e =>
    rcases before_parent a e with h | h
    · omega
    · exact h
  | step b e ih =>
    rcases before_parent a e with h | h
    · have := b.lt; omega
    · exact ih h

def Arc (M : RowMountain) (q i j : Nat) : Prop :=
  ∃ r, (M.row r).Ancestor i j ∧ M.rootAt r j = q

namespace Arc
variable {M : RowMountain} {q u i j t : Nat}

theorem row (h : Arc M q i j) :
    (M.row (M.height q)).Ancestor i j ∧ M.rootAt (M.height q) j = q := by
  obtain ⟨r,a,rfl⟩ := h
  rw [M.root_height (Nat.le_of_lt (height_from_ancestor a))]
  exact ⟨a,rfl⟩

theorem intro_row (a : (M.row (M.height q)).Ancestor i j)
    (e : M.rootAt (M.height q) j = q) : Arc M q i j := ⟨_,a,e⟩

theorem src (h : Arc M q i j) : M.rootAt (M.height q) i = q :=
  (ParentForest.root_eq_of_ancestor h.row.1).symm.trans h.row.2

theorem le (h : Arc M q i j) : q ≤ i := Nat.le_trans (Nat.le_of_eq h.src.symm) (M.rootAt_le _ _)

theorem lt (h : Arc M q i j) : i < j := h.row.1.lt

theorem link (h : Arc M q i j) : Link M q i j :=
  ⟨_,h.row.1,Nat.le_of_eq h.row.2.symm⟩

theorem self (h : Arc M q i j) : Arc M q q j := by
  rcases (M.rootAt_eq_iff_path rfl).mp h.row.2 with a | e
  · exact intro_row a h.row.2
  · have := h.le; have := h.lt; omega

theorem to_src (h : Arc M q i j) (l : q < i) : Arc M q q i := by
  rcases (M.rootAt_eq_iff_path rfl).mp h.src with a | e
  · exact intro_row a h.src
  · omega

theorem trans (h : Arc M q i j) (g : Arc M q j t) : Arc M q i t :=
  intro_row (h.row.1.trans g.row.1) g.row.2

theorem cancel (h : Arc M q i t) (g : Arc M q j t) (l : i < j) : Arc M q i j :=
  intro_row (common_ancestor h.row.1 g.row.1 l) g.src

theorem rise (h : Arc M q i j) (g : Arc M u u i) (l : u ≤ q) : Arc M u i j := by
  obtain ⟨r,a,e⟩ := h
  have ei : M.rootAt r i = q := (ParentForest.root_eq_of_ancestor a).symm.trans e
  have le : M.height u ≤ r := by
    apply Nat.le_of_not_lt
    intro less
    have hi := M.rootAt_strict_mono less (Nat.le_of_lt (height_from_ancestor g.row.1))
    rw [g.row.2,ei] at hi
    omega
  have b := ParentForest.Refines.ancestor (M.refines_le le) a
  exact intro_row b ((ParentForest.root_eq_of_ancestor b).trans g.row.2)

theorem lower (h : Arc M q i j) (p : Arc M u u q) : Arc M u i j := by
  have le := Nat.le_of_lt p.lt
  rcases Nat.eq_or_lt_of_le h.le with eq|lt
  · subst q; exact h.rise p le
  · exact h.rise (p.trans ((h.to_src lt).rise p le)) le

theorem from_root (h : Arc M q i j) (p : Arc M u u j) (le : u ≤ q) :
    Arc M u i j := by
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact h
  · have hq := h.self
    have hh : M.height u < M.height q :=
      row_below_of_root_lt (show M.rootAt (M.height u) j < M.rootAt (M.height q) j by
        rw [p.row.2,hq.row.2]; exact lt)
    exact intro_row (ParentForest.Refines.ancestor (M.refines_le (Nat.le_of_lt hh)) h.row.1)
      p.row.2

theorem next_layer {a : RootedRow} {k K} (h : Arc (originalMountain a K) q i j) (hk : k < K) :
    Arc (originalMountain a k) i i j := by
  obtain ⟨r,path,_⟩ := h
  have b := ParentForest.Refines.ancestor (layers_refines a hk)
    (ParentForest.Refines.ancestor (rows_refines_base (layers a K).row (layers a K).positive r) path)
  obtain ⟨hi,eq⟩ := rawExtract_ancestor_rootAt (layers a k).row (layers a k).positive b
  let M := originalMountain a k
  change M.height i < M.height j at hi
  change M.rootAt (M.height i) j = i at eq
  rcases (M.rootAt_eq_iff_path rfl).mp eq with g | g
  · exact intro_row g eq
  · subst i; omega

end Arc

namespace Link
variable {M : RowMountain} {q i j : Nat}

theorem toArc (h : Link M q i j) (a : q = i ∨ Arc M q q i) : Arc M q i j := by
  rcases a with rfl | a
  · exact h.exact_row h
  obtain ⟨r,p,b⟩ := h
  exact Arc.rise (q:=M.rootAt r j) ⟨r,p,rfl⟩ a b

theorem iff_arc : Link M q i j ↔ ∃ u, Arc M u i j ∧ q ≤ u := by
  constructor
  · rintro ⟨r,p,l⟩
    exact ⟨_,⟨r,p,rfl⟩,l⟩
  · rintro ⟨u,h,l⟩
    exact h.link.mono l

end Link

namespace Agrees
variable {A B : Tower} {n k q i j : Nat}

theorem arc (e : Agrees A B n) (hj : j < n) (h : Arc (A k) q i j) :
    Arc (B k) q i j := by
  obtain ⟨r,p,eq⟩ := h
  exact ⟨_,ParentForest.ancestor_prefix_forward _ _ n (e k r) p hj,(e.root hj).symm.trans eq⟩

theorem arc_iff (e : Agrees A B n) (hj : j < n) :
    Arc (A k) q i j ↔ Arc (B k) q i j :=
  ⟨e.arc hj,e.flip.arc hj⟩
end Agrees

theorem Maps.arc {A B : Tower} {f : Nat → Nat} {n k q i j}
    (h : Maps A B f n) (hj : j < n) (a : Arc (A k) q i j) :
    Arc (B k) (f q) (f i) (f j) := by
  obtain ⟨r,b,rfl⟩ := a
  exact h.exact_ancestor hj b

end OneY.Normalization
