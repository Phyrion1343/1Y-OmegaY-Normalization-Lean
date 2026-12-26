import ScaleFiniteRun

/-!
Height is one plus the leading degree. Among available addresses only a single free letter requires a separate estimate.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Addr
variable {P H K k L g h : Addr} {a i j d e q n m t r : ℕ} {f : ℕ → ℕ}
def height : Addr → ℕ
  | sky => 0
  | tip P _ d => if P = sky then d+1 else P.height

@[simp] theorem height_sky : height sky = 0 := rfl
@[simp] theorem height_first : height (tip sky i d) = d+1 := by simp [height]
theorem height_tip (z : P ≠ sky) : (P.tip i d).height = P.height := by simp [height,z]

@[simp] theorem height_map (f : ℕ → ℕ) (P : Addr) : (P.map f).height = P.height := by
  induction P with
  | sky => rfl
  | tip P i d ih =>
    rw [map_tip,height,height,ih]
    cases P <;> simp [map]

theorem height_lip (_v : k.Valid) (e : k.lip a ≠ sky) : (k.lip a).height = k.height := by
  rcases lip_cases (h:=k) (a:=a) with s|⟨P,d,rfl,w⟩
  · rw [s]
  rw [w] at e ⊢
  exact (height_tip e).symm

theorem degree_lt (v : k.Valid) (e : k ≠ sky) : k.deg < k.height := by
  induction k with
  | sky => contradiction
  | tip k i d ih =>
    by_cases w : k = sky
    · subst k;exact Nat.lt_succ_self _
    rw [height_tip w]
    exact ((permits_iff w).mp v.2.2).trans (ih v.1 w)

theorem first_upper (v : k.Valid) (s : k ≠ sky) (l : k.q ≤ i)
    (e : tip sky i d ≤ k) : d+1 ≤ k.height := by
  cases k with
  | sky => contradiction
  | tip P j b =>
    change j ≤ i at l
    rcases l.eq_or_lt with rfl|w
    · obtain rfl := le_antisymm (le_sky P) (base_mono v.1 v.2.1 e)
      rw [height_first]
      exact Nat.succ_le_succ (le_of_not_gt fun y => e.not_gt (tip_right _ _ y))
    exact (e.not_gt (lt_tip v w (lt_sky s) _)).elim

end Addr
namespace Table
variable {A B F X Y W T S : Table} {h k P K H : Addr} {i j t a d x n m q r : ℕ}

/-- A bound on actual bits only. No bound is required for the free letters of a column. -/
def Limited (A : Table) (n : ℕ) := ∀ ⦃k i j⦄, A k i j → k.height ≤ n

theorem limited_loc (v : Loc A i k) (p : ∀ ⦃H r⦄, A H r i → H.height ≤ n)
    (w : K.Valid) (e : K ≠ .sky) (l : K.q ≤ i) (y : k ≤ K) (m : K.height ≤ n) :
    k.height ≤ n := by
  rcases v.atCol with b|⟨P,d,rfl,rfl|b⟩
  · exact p b
  · exact (Addr.first_upper w e l y).trans m
  rw [Addr.height_tip (pos b)]
  exact p b
end Table

end OmegaY.Normalization.Scale
