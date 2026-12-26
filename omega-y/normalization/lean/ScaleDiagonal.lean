import ScaleSimulation

/-!
Universal finite tables. At each source i take the complete
initial segment bounded by the singleton (i,K). This proves
accessibility without having to identify a particular seed.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

def maxColumn (A : Table) (x k : ℕ) : Column :=
  fun h i => i < x ∧ Loc A i h ∧ h ≤ bare i k

def Full (A : Table) (x k : ℕ) : Prop :=
  ∀ ⦃h i j⦄, j < x → (A h i j ↔ maxColumn A j k h i)

theorem max_order (p : A.Full x k) (l : i < x) :
    Agree (A.maxColumn x k) (col A i) i := by
  intro h t e
  exact ⟨fun y => (p l).mpr ⟨e,y.2⟩,fun y => ⟨e.trans l,((p l).mp y).2⟩⟩

theorem max_fit (p : A.Full x k) : Fits A x (A.maxColumn x k) where
  shape := fun ⦃_ _⦄ t => ⟨t.2.1,t.1⟩
  branch := fun ⦃_ _ _ _⦄ t l _ => max_order p t.1 l
  lower := fun ⦃_ _ _⦄ t v l => ⟨t.1,v,l.trans t.2.2⟩
  finite := by
    let s := fun i => {h | Loc A i h ∧ h ≤ bare i k}
    have f : (⋃ i ∈ Set.Iio x, s i).Finite :=
      (Set.finite_Iio x).biUnion fun i _ => local_finite (Loc.head i k A)
    refine f.subset ?_
    rintro h ⟨i,l,v,z⟩
    exact Set.mem_biUnion (show i ∈ Set.Iio x from l) (show h ∈ s i from ⟨v,z⟩)
  localOrder := fun ⦃_ _⦄ t => (max_order p t.1).dom

theorem max_congr (s : A.Same B x) (v : j ≤ x) :
    A.maxColumn j k = B.maxColumn j k :=
  column_eq fun _ _ => and_congr_right fun t =>
    and_congr_left fun _ => s.loc (t.trans_le v)

theorem full_exists (x k : ℕ) : ∃ A : Table, A.n = x ∧ A.Ordered ∧ A.Full x k := by
  induction x with
  | zero =>
    let A := ofColumns 0 (fun _ _ _ => False) (fun _ _ => fits_zero _ _)
    exact ⟨A,rfl,fun ⦃_ _⦄ _ ⦃_ _⦄ _ e => (e.2.elim),fun ⦃_ _ _⦄ l => (Nat.not_lt_zero _ l).elim⟩
  | succ x ih =>
    obtain ⟨A,_,o,p⟩ := ih
    let M := A.put x _ (max_fit p)
    have s : Same M A x := put_same _
    refine ⟨M,rfl,o.put _ (fun _ l => (max_order p l).dom),?_⟩
    intro h i j l
    have y := Nat.le_of_lt_succ l
    rw [max_congr s y]
    rcases y.eq_or_lt with rfl|t
    · exact put_last _
    exact (s t).trans (p t)

theorem into_full (p : B.Full A.n k) (v : A.n ≤ B.n)
    (w : ∀ {h i j}, A h i j → h.deg < k) : Into A B := by
  refine ⟨id,fun l => l.trans_le v,fun l _ => l,?_⟩
  intro h i j l t
  induction j using Nat.strongRecOn generalizing i h with
  | ind j ih =>
    rw [Addr.map_id,id_eq,id_eq]
    have leq : h ≤ bare i k := le_of_not_gt fun g =>
      (w t).not_ge (bare_bound (valid t) (size t) (pos t) g.le)
    have c : Carries A B id j :=
      fun ⦃_ _ _⦄ e z => ih _ e (e.trans l) z
    have hv := c.loc strictMono_id (lt t) (loc t)
    rw [Addr.map_id] at hv
    exact (p l).mpr ⟨lt t,hv,leq⟩

open Expansion.Dynamics (Expr) in
theorem diagonal (A : Table) : ∃ s : Expr, Into A (code s) := by
  obtain ⟨k,v⟩ := ((all_finite A).image Addr.deg).bddAbove
  obtain ⟨B,w,o,p⟩ := full_exists A.n (k+1)
  obtain ⟨s,rfl⟩ := o.represent
  exact ⟨s,into_full p w.ge (fun y => Nat.lt_succ_of_le (v ⟨_,⟨_,_,y⟩,rfl⟩))⟩

end Table

end OmegaY.Normalization.Scale
