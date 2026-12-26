import Levels

/-! # An infinite execution would require unbounded width -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C : Table} {i j : Nat}

theorem Change.join (h : Change A B i) (u : Change B C j) : ∃ k, Change A C k := by
  have eq := u.rank.trans h.rank
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact ⟨i,u.valid,(u.old.restrict (Nat.le_of_lt l)).trans h.old,
      h.advance.change_right (u.old.restrict l),eq⟩
  · subst j
    exact ⟨i,u.valid,u.old.trans h.old,h.advance.trans u.advance h.old.symm,eq⟩
  exact ⟨j,u.valid,u.old.trans (h.old.restrict (Nat.le_of_lt l)),
    (h.old.restrict l).short u.advance,eq⟩

theorem Change.ne (h : Change A B i) : A ≠ B := by
  rintro rfl
  exact h.advance.miss ((Same.refl A (i+1)).match_col (Nat.lt_succ_self i))

def March (s : Nat → Table) := ∀ i, CoreStep (s i) (s (i+1))

namespace March
variable {s : Nat → Table} (v : March s)
include v

theorem progress (l : i < j) : ∃ k, Change (s i) (s j) k := by
  induction j, l using Nat.le_induction with
  | base => exact (CoreStep.edit (v i)).change
  | succ j _ ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,u⟩ := (CoreStep.edit (v j)).change
    exact h.join u

theorem distinct : Function.Injective s := by
  intro i j h
  rcases Nat.lt_trichotomy i j with l|l|l
  · obtain ⟨_,e⟩ := v.progress l;exact (e.ne h).elim
  · exact l
  obtain ⟨_,e⟩ := v.progress l;exact (e.ne h.symm).elim

theorem levels : ∃ n, ∀ i, Limited (s i) n := by
  obtain ⟨m,w⟩ := (s 0).finite
  refine ⟨m,?_⟩
  intro i
  induction i with
  | zero => exact fun ⦃_ _ _ _⦄ e => w e
  | succ i ih => exact (v i).limited ih

/-- Uniform width alone rules out an infinite run. -/
theorem unbounded (m : Nat) : ∃ i, m < (s i).n := by
  classical
  obtain ⟨n,w⟩ := v.levels
  by_contra z
  have h : ∀ i, (s i).n ≤ m := fun i => Nat.le_of_not_lt (fun g => z ⟨i,g⟩)
  let sig : Nat → Fin (m+1) × (Fin n → Fin m → Fin m → Fin m → Bool) := fun i =>
    (⟨(s i).n,Nat.lt_succ_of_le (h i)⟩,fun k q x y => decide (s i k q x y))
  have eq : Function.Injective sig := by
    intro i j e
    have l : (s i).n = (s j).n := congrArg (fun a => a.1.val) e
    have b : ∀ k q x y, k < n → q < m → x < m → y < m →
        (s i k q x y ↔ s j k q x y) := by
      intro k q x y hk hq hx hy
      have u := congrArg (fun a => a.2 ⟨k,hk⟩ ⟨q,hq⟩ ⟨x,hx⟩ ⟨y,hy⟩) e
      simpa [sig] using u
    apply v.distinct
    apply Table.ext l
    intro k q x y hy
    have hy' := Nat.lt_of_lt_of_le hy (h i)
    exact ⟨fun t => (b k q x y (w i t) (by have := lt t;have := le t;omega)
      (Nat.lt_trans (lt t) hy') hy').mp t,
      fun t => (b k q x y (w j t) (by have := lt t;have := le t;omega)
      (Nat.lt_trans (lt t) hy') hy').mpr t⟩
  haveI := Finite.of_injective sig eq
  exact not_finite Nat
end March

end OneY.Normalization.Table
