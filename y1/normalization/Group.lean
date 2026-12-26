import Table

/-!
# Replacing columns by consecutive groups

f i is the right endpoint of group i. A projected path with a root or
a parent inside a group must reach the end of that group. Those two
local requirements account for the new reference rows and the paths
through the seams respectively.
-/
namespace OneY.Normalization
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Stretch where
  up : Nat → Nat
  dn : Nat → Nat
  strict : ∀ {i j}, i < j → up i < up j
  adj : ∀ {i j}, dn i ≤ j ↔ i ≤ up j

namespace Stretch
instance : CoeFun Stretch (fun _ => Nat → Nat) := ⟨Stretch.up⟩

variable {i j a d : Nat}
theorem mono (f : Stretch) (l : i ≤ j) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (f.strict l)

theorem reflects (f : Stretch) (l : f i ≤ f j) : i ≤ j :=
  Nat.le_of_not_lt (fun h => Nat.not_le.mpr (f.strict h) l)

theorem infl (f : Stretch) (i : Nat) : i ≤ f (f.dn i) := f.adj.mp (Nat.le_refl _)
@[simp] theorem project (f : Stretch) (i : Nat) : f.dn (f i) = i := by
  apply Nat.le_antisymm (f.adj.mpr (Nat.le_refl _))
  exact f.reflects (f.infl _)

theorem dn_mono (f : Stretch) (l : i ≤ j) : f.dn i ≤ f.dn j :=
  f.adj.mpr (Nat.le_trans l (f.infl j))

theorem before (f : Stretch) (l : f.dn i < j) : i < f j :=
  Nat.lt_of_le_of_lt (f.infl _) (f.strict l)

theorem follows (f : Stretch) (l : f i < j) : i < f.dn j :=
  Nat.lt_of_not_ge (fun g => Nat.not_le.mpr l (f.adj.mp g))

theorem across (f : Stretch) (l : f.dn i < f.dn j) : f (f.dn i) < j :=
  Nat.lt_of_not_ge (fun g => Nat.not_le.mpr l (f.adj.mpr g))

def one : Stretch := ⟨id,id,fun l => l,Iff.rfl⟩
def shift (a d : Nat) : Stretch :=
  ⟨push a d,pull a d,fun l => push_strict a d l,pull_le_iff⟩

def comp (g f : Stretch) : Stretch :=
  ⟨fun i => g (f i),fun i => f.dn (g.dn i),fun l => g.strict (f.strict l), f.adj.trans g.adj⟩
end Stretch

namespace Table
variable {A B C : Table} {f g : Stretch} {k q p i j v n m : Nat}

def Stop (A : Table) (f : Stretch) (k q i : Nat) :=
  i = f (f.dn i) ∨ A k q i (f (f.dn i))

theorem stop_right (A : Table) (f : Stretch) (k q i : Nat) : Stop A f k q (f i) :=
  .inl (by rw [f.project])

def Admit (A : Table) (f : Stretch) (k q i : Nat) :=
  Stop A f k q q ∧ Stop A f k q i

/-- The exact bit-level version of min and floor under a grouped map. -/
def Packed (A B : Table) (f : Stretch) (n : Nat) : Prop :=
  ∀ ⦃k q i j⦄, j < n → f.dn i < j →
    (B k q i (f j) ↔ Admit B f k q i ∧ A k (f.dn q) (f.dn i) j)

namespace Packed
theorem restrict (h : Packed A B f n) (l : m ≤ n) : Packed A B f m :=
  fun ⦃_ _ _ _⦄ e u => h (Nat.lt_of_lt_of_le e l) u

theorem image (h : Packed A B f n) (hj : j < n) : B k (f q) (f i) (f j) ↔ A k q i j := by
  by_cases l : i < j
  · have t := h (q:=f q) (k:=k) (i:=f i) hj (by rw [f.project]; exact l)
    rw [f.project,f.project,and_iff_right (show Admit B f k (f q) (f i) from
      ⟨stop_right _ _ _ _ _,stop_right _ _ _ _ _⟩)] at t
    exact t
  have u : f j ≤ f i := f.mono (Nat.le_of_not_lt l)
  exact iff_of_false (fun t => Nat.not_le.mpr (lt t) u) (fun t => l (lt t))

theorem under (h : Packed A B f n) (a : B k q i (f j)) (hj : j < n) (l : f.dn i < j) :
    A k (f.dn q) (f.dn i) j := ((h hj l).mp a).2

theorem root_stop (h : Packed A B f n) (a : B k q q (f j)) (hj : j < n) :
    Stop B f k q q := by
  rcases Nat.eq_or_lt_of_le (f.adj.mpr (Nat.le_of_lt (lt a))) with e|l
  · exact .inr (by rw [e]; exact a)
  · exact ((h hj l).mp a).1.1

/-- With a projected root and an unprojected endpoint in the same
group, membership follows from the condition on the group endpoint. -/
theorem local_src (h : Packed A B f n) (adm : Admit B f k q i) (l : q < i)
    (hi : f.dn i < n) (anc : f.dn q < f.dn i → A k (f.dn q) (f.dn q) (f.dn i)) :
    B k q q i := by
  rcases adm.2 with e|a
  · have g : B k q q (f (f.dn i)) := by
      rcases Nat.eq_or_lt_of_le (f.dn_mono (Nat.le_of_lt l)) with v|v
      · have w := adm.1
        unfold Stop at w; rw [v] at w
        exact w.resolve_left (by omega)
      · exact (h hi v).mpr ⟨⟨adm.1,adm.1⟩,anc v⟩
    exact e.symm ▸ g
  · exact source a l

theorem congr (h : Packed A B f n) (e : Same A C n) : Packed C B f n :=
  fun ⦃_ _ _ _⦄ l t => (h l t).trans (and_congr_right fun _ => e l)

theorem same (h : Packed A B f n) (e : Same B C m) (endpoints : ∀ j, j < n → f j < m) :
    Packed A C f n := by
  intro k q i j hj l
  have r := endpoints j hj
  rw [← e r,h hj l]
  have t : f (f.dn i) < m := Nat.lt_trans (f.strict l) r
  by_cases w : q ≤ i
  · have s := Nat.lt_of_le_of_lt (f.mono (f.dn_mono w)) t
    simp only [Admit,Stop,e s,e t]
  · constructor
    · rintro ⟨a,b⟩
      have hs := h
      have z := (hs hj l).mpr ⟨a,b⟩
      exact False.elim (w (le z))
    · rintro ⟨⟨a,p⟩,b⟩
      have v := le b
      have s := Nat.lt_of_le_of_lt (f.mono v) t
      exact ⟨⟨by unfold Stop at a ⊢; rwa [e s], by unfold Stop at p ⊢; rwa [e t]⟩,b⟩

theorem one (A : Table) (n : Nat) : Packed A A Stretch.one n :=
  fun ⦃_ _ _ _⦄ _ _ => (and_iff_right (show Admit _ _ _ _ _ from ⟨.inl rfl,.inl rfl⟩)).symm

end Packed
end Table
end OneY.Normalization
