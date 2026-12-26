import Lineage
import Growing

/-! # Ordering row labels using finitely many origins -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

/-- Codes of actual rows. The value zero is reserved for the
absence of a same-origin predecessor. -/
def price (o : Nat → Nat) (n K r : Nat) := K*(n+1) + o r + 1

theorem price.mono (h : o i ≤ p₀ j) : price o n k i ≤ price p₀ n k j :=
  Nat.add_le_add_right (Nat.add_le_add_left h _) _

theorem price.up (u : o q < n) (l : k < K) : price o n k q < price p₀ n K r := by
  have t := Nat.mul_le_mul_right (n+1) l
  rw [Nat.succ_mul] at t
  unfold price;omega

theorem price.bound (u : o q < n) (l : k < M) : price o n k q < M*(n+1) := by
  have t := Nat.mul_le_mul_right (n+1) l
  rw [Nat.succ_mul] at t
  unfold price;omega

theorem RowAt.before (h : RowAt A i k q) (v : RowAt A i k r) (l : q < r) : A k q q r := by
  rcases v with rfl|v
  · exact h.resolve_left (Nat.ne_of_lt l)
  exact prior (h.resolve_left (by have := lt v;omega)) v l

theorem RowAt.live (h : RowAt A i k q) (u : Ordered A) (l : Live A i) : Live A q := by
  rcases h.path with rfl|t
  · exact l
  exact t.live u

theorem Mark.row (z : Mark A d i J r) : RowAt A i J (renew d i r) := by
  unfold renew;split
  · exact .inl rfl
  exact .inr (root z.label.bit)

namespace Tagged
variable (v' : Tagged A o n) (w : Ordered A)
include v' w

theorem reach_row (u : Live A i) (b : A k q q i) (e : o q = o i) :
    ∃ d J r, o d = o i ∧ Mark A d i J r ∧ A k d d i := by
  suffices ∀ m q, i-q = m → A k q q i → o q = o i →
      ∃ d J r, o d = o i ∧ Mark A d i J r ∧ A k d d i from this _ _ rfl b e
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q h t y
    obtain ⟨c,g,p⟩ := (touch t).child
    have l := g.path.lt
    have u' : Live A c := by
      rcases p with rfl|p
      · exact u
      exact p.live w
    have a := (v' u').above g
    have f := v'.along w p u
    obtain ⟨J,r,z⟩ := a.2 (by omega)
    rcases p with rfl|p
    · exact ⟨_,_,_,y,z,t⟩
    have s := p.lt
    exact ih _ (by omega : i-c < m) c rfl (z.request w p u t) (by omega)

theorem unequal (l : Live A i) (f : RowAt A i k q) (g : RowAt A i k r)
    (u : q < r) (s : Static A i k r) (e : o q = o r) :
    r = i ∧ ∃ d J a, o d = o i ∧ Mark A d i J a ∧ A k d d i := by
  obtain ⟨d,J,a,y,h,b⟩ := v'.reach_row w (g.live w l) (f.before g u) e
  rcases g.path with rfl|p
  · exact ⟨rfl,_,_,_,y,h,b⟩
  exact False.elim (s (high_iff_tall.mpr ((h.grows.tall w p l).lower_key (h.at_renew b))))

theorem row_price (l : Live A i) (f : RowAt A i k q) (g : RowAt A i K r)
    (u : k < K ∨ k = K ∧ q ≤ r) : price o n k q ≤ price o n K r := by
  rcases u with z|⟨rfl,z⟩
  · exact Nat.le_of_lt (price.up (v' (f.live w l)).bound z)
  exact price.mono (v'.along w (f.path.earlier g.path z) (g.live w l))


theorem above_mark (l : Live A i) (f : Mark A d i J s) (e : o d = o i)
    (g : RowAt A i K r) (v : Static A i K r)
    (z : J < K ∨ J = K ∧ renew d i s < r) :
    price o n J s < price o n K r := by
  rcases z with z|⟨rfl,z⟩
  · exact price.up (v' ((at_row f.label.bit).live w (f.parent.path.live w))).bound z
  have h : price o n J s = price o n J (renew d i s) := by
    unfold renew;split
    · subst s;unfold price;rw [e]
    rfl
  rw [h]
  have m := v'.row_price w l f.row g (.inr ⟨rfl,Nat.le_of_lt z⟩)
  apply Nat.lt_of_le_of_ne m
  intro a
  obtain ⟨rfl,p,k,t,_,b,u⟩ := v'.unequal w l f.row g z v (by unfold price at a;omega)
  have y := f.parent.only_parent b.parent
  subst p
  have q := f.level u
  unfold renew at z;split at z <;> omega
end Tagged

end OneY.Normalization.Table
