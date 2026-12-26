import ScalePrefix

/-!
Initial segments and replacement of the last column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {X Y : Bits} {i j : ℕ} {h : Addr} {U V : Column}

theorem Loc.transfer (e : col X i = col Y i) : Loc X i h ↔ Loc Y i h := by
  have t : ∀ g r, X g r i = Y g r i := fun g r => congrFun (congrFun e g) r
  constructor <;> rintro ⟨v,f⟩ <;> refine ⟨v,?_⟩
  · simpa only [Free,t] using f
  simpa only [Free,t] using f

theorem column_eq (e : ∀ h i, U h i ↔ V h i) : U = V :=
  funext fun h => funext fun i => propext (e h i)

theorem Fits.transfer (e : Fits X j U)
    (s : ∀ i, i < j → col X i = col Y i) : Fits Y j U where
  shape := by
    intro h i t
    have l := (e.shape t).2
    exact ⟨(Loc.transfer (s i l)).mp (e.shape t).1,l⟩
  branch := by
    intro h i g t p l v
    rw [e.branch p l v]
    change col X i g t ↔ col Y i g t
    rw [s i (e.shape p).2]
  lower := by
    intro h i g t l v
    exact e.lower t ((Loc.transfer (s i (e.shape t).2)).mpr l) v
  finite := e.finite
  localOrder := by
    intro h i t
    rw [← s i (e.shape t).2]
    exact e.localOrder t

theorem fits_zero (X : Bits) (i : ℕ) : Fits X i (fun _ _ => False) where
  shape := fun ⦃_ _⦄ a => a.elim
  branch := fun ⦃_ _ _ _⦄ a => a.elim
  lower := fun ⦃_ _ _⦄ a => a.elim
  finite := by simp [Finitely]
  localOrder := fun ⦃_ _⦄ a => a.elim

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

theorem Same.colEq (s : Same A B m) (l : j < m) : col A j = col B j :=
  column_eq fun _ _ => s l
theorem Same.loc (s : Same A B m) (l : i < m) : Loc A i h ↔ Loc B i h :=
  Loc.transfer (s.colEq l)
theorem Same.fits (s : Same A B m) (l : i ≤ m) (v : Fits A i U) : Fits B i U :=
  v.transfer fun _ t => s.colEq (t.trans_le l)

def ofColumns (n : ℕ) (X : Bits)
    (f : ∀ j, j < n → Fits X j (col X j)) : Table where
  n := n
  bit := fun h i j => j < n ∧ X h i j
  width := fun ⦃_ _ _⦄ v => v.1
  fits := by
    intro j
    let Y : Bits := fun h i j => j < n ∧ X h i j
    have eq (j : ℕ) (l : j < n) : col Y j = col X j :=
      column_eq fun _ _ => and_iff_right l
    change Fits Y j (col Y j)
    by_cases l : j < n
    · rw [eq j l]
      exact (f j l).transfer fun i t => (eq i (t.trans l)).symm
    have z : col Y j = fun _ _ => False := by funext g r; simp [col,Y,l]
    rw [z]
    exact fits_zero _ _

def take (A : Table) (m : ℕ) : Table :=
  ofColumns (min m A.n) A (fun i _ => A.fits i)

@[simp] theorem take_bit : A.take m h i j ↔ j < m ∧ A h i j := by
  change j < min m A.n ∧ A h i j ↔ _
  exact ⟨fun e => ⟨(lt_min_iff.mp e.1).1,e.2⟩,
    fun e => ⟨lt_min e.1 (bound e.2),e.2⟩⟩

@[simp] theorem take_n (A : Table) (m : Nat) : (A.take m).n = min m A.n := rfl

theorem take_same (A : Table) (m : Nat) : Same (A.take m) A m :=
  fun ⦃_ _ _⦄ l => take_bit.trans (and_iff_right l)

theorem take_eq (h : Same A B m) (ha : m ≤ A.n) (hb : B.n = m) : A.take m = B :=
  ((take_same A m).trans h).eq (Nat.min_eq_left ha) hb

theorem take_long (h : A.n ≤ m) : A.take m = A :=
  ((take_same A m).restrict h).eq (Nat.min_eq_right h) rfl

theorem take_take (A : Table) (h : m ≤ x) : (A.take x).take m = A.take m := by
  apply ext
  · simp only [take_n,← Nat.min_assoc,Nat.min_eq_left h]
  · intro k i j l
    simp only [take_bit]
    have : j < m := Nat.lt_of_lt_of_le l (Nat.min_le_left _ _)
    simp [this,Nat.lt_of_lt_of_le this h]

def put (A : Table) (x : Nat) (U : Column) (h : Fits A.bit x U) : Table :=
  ofColumns (x+1) (fun g i j => if j = x then U g i else A g i j) (by
    intro j l
    let Y : Bits := fun g i j => if j = x then U g i else A g i j
    have s (i : ℕ) (t : i < x) : col A i = col Y i := by funext g r; simp [col,Y,t.ne]
    change Fits Y j (col Y j)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
    · have eq : col Y j = U := by funext g r; simp [col,Y]
      rw [eq]
      exact h.transfer s
    rw [← s j t]
    exact (A.fits j).transfer fun i v => s i (v.trans t))

@[simp] theorem put_n (f : Fits A.bit x U) : (A.put x U f).n = x+1 := rfl

@[simp] theorem put_last (f : Fits A.bit x U) : (A.put x U f) h i x ↔ U h i := by
  simp [put,ofColumns]

theorem put_same (f : Fits A.bit x U) : Same (A.put x U f) A x := by
  intro g i j l
  simp [put,ofColumns,l.ne,l.le]

theorem column_ext (same : Same A B j) (ha : A.n = j+1) (hb : B.n = j+1)
    (colEq : ∀ {g i}, A g i j ↔ B g i j) : A = B := by
  apply ext (ha.trans hb.symm)
  intro k i t l
  rw [ha] at l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | e
  · exact colEq
  · exact same e

end Table

end OmegaY.Normalization.Scale
