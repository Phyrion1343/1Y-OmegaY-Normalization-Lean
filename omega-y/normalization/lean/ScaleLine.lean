import ScaleGreatest

/-!
Consecutive tails after an arbitrary grouped prefix, allowing an unused gap immediately before the tail.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
def Linear (f : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ ⦃j⦄, m ≤ j → f j = f m + (j-m)

theorem Linear.diff (h : Linear f m) (a : m ≤ i) (b : i ≤ j) : f j = f i + (j-i) := by
  rw [h (a.trans b),h a];omega

theorem Linear.succ (h : Linear f m) (a : m ≤ i) : f (i+1) = f i+1 := by
  rw [h (Nat.le_succ_of_le a),h a]; omega

theorem Linear.sub (h : Linear f m) (a : m ≤ i) : Linear f i :=
  fun ⦃_⦄ b => h.diff a b

theorem Linear.back (h : Linear f m) (a : f m ≤ i) : f (m+(i-f m)) = i := by
  rw [h (by omega : m ≤ m+(i-f m))]; omega

theorem Linear.comp (h : Linear f m) (z : Linear s (f m)) : Linear (s ∘ f) m := by
  intro i a
  change s (f i) = s (f m) + (i-m)
  have l : f m ≤ f i := by rw [h a];omega
  rw [z l,h a]; omega

theorem linear_shift (a d : Nat) : Linear (push a d) a :=
  fun ⦃_⦄ l => by rw [push_right l,push_at]; omega

theorem select_group (p : t ≤ f i) : ∃ j, j ≤ i ∧ Group f j t := by
  have e : ∃ j, t ≤ f j := ⟨i,p⟩
  exact ⟨_,Nat.find_min' e p,Nat.find_spec e,fun ⦃_⦄ l =>
    lt_of_not_ge (Nat.find_min e l)⟩

theorem Linear.thin (v : Linear f m) (l : m < i) : Single f i := by
  intro t w
  have z : f i = f (i-1) + 1 := by rw [← v.succ (by omega : m ≤ i-1),Nat.sub_add_cancel (by omega)]
  obtain ⟨j,b,y⟩ := select_group (show t ≤ f (i-1) by omega)
  exact ⟨j,by omega,y⟩

def ClearAt (B : Table) (f : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ ⦃g t⦄, B g t (f j) → ∃ i, i < j ∧ Group f i t

theorem Single.clear (v : Single f j) : ClearAt B f j := fun ⦃_ _⦄ e => v (lt e)

namespace Span
theorem round_clean (p : Span A B f j)
    (back : ∀ {g i t}, i < j → Group f i t → B g t (f j) →
      B.Foot g t (f i) ∧ A.Covered f i j g)
    (direc : ClearAt B f j) :
    Rounding A B f j := by
  apply Rounding.of_real p.strict
  intro b u
  obtain ⟨i,ij,e⟩ := direc u
  obtain ⟨w,h,y,d⟩ := back ij e u
  obtain ⟨c,l,v,z⟩ := (p.round ij).iff_le p.strict w.arrive (valid y) d
  exact ⟨c,dest (lower y l z),v⟩

theorem grow_clean (p : Span A B f j)
    (carry : ∀ {h i}, A h i j → B (h.map f) (f i) (f j))
    (back : ∀ {g i t}, i < j → Group f i t → B g t (f j) →
      B.Foot g t (f i) ∧ A.Covered f i j g)
    (d : ClearAt B f j) :
    Span A B f (j+1) := by
  refine ⟨p.strict,?_,?_,?_⟩
  · intro h i k l e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|y
    · exact carry e
    exact p.carry y e
  · intro h i t k l e a v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|y
    · exact back e a v
    exact p.back y e a v
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|y
  · exact p.round_clean back d
  exact p.round y


theorem add_clear (p : Span A B f j) : ClearAt p.add f j := by
  intro g t b
  obtain ⟨i,d,_,h,w,_⟩ := p.add_last.mp b
  exact ⟨i,lt w,d⟩

theorem added (p : Span A B f j) : Span A p.add f (j+1) := by
  apply (p.target p.add_same.symm (fun _ t => p.strict t)).grow_clean _ _ p.add_clear
  · intro h i v
    exact p.add_last.mpr ((p.spread_leader (lt v) (A.fits j)).mpr v)
  intro g i t ij z v
  obtain ⟨y,w⟩ := (spread_iff z).mp (p.add_last.mp v)
  exact ⟨(Foot.same p.add_same (p.strict ij)).mpr y,w⟩
end Span

end Table

end OmegaY.Normalization.Scale
