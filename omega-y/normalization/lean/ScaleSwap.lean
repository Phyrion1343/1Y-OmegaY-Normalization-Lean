import ScaleTouch

/-!
Commutation of a background substitution with an independent insertion.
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
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
theorem add_on (h : Linear f m) (l : m ≤ i) (d : Nat) : f (i+d) = f i+d := by
  rw [h.diff l (by omega : i ≤ i+d)]; omega

theorem commute_linear (p : StrictMono f) (h : Linear f m) (d : Nat) :
    f ∘ push m d = push (f m) d ∘ f := by
  funext i
  change f (push m d i) = push (f m) d (f i)
  rcases Nat.lt_or_ge i m with l|l
  · rw [push_left l,push_left (p l)]
  · rw [push_right l,push_right (p.monotone l),add_on h l]

theorem Rebase.unique (a : Rebase A B f m) (b : Rebase A C f m)
    (s : Same B C (f m)) : B = C :=
  (a.same_tail b s (Same.refl _ _) a.size).eq a.width b.width

/-- A prefix change transports each independent insertion to the same slot. -/
theorem Ins.rebased (h : Ins A B m d) (a : Rebase A X f m)
    (b : Rebase B Y f m) (s : Same Y X (f m)) : Ins X Y (f m) d := by
  have l : m+d ≤ B.n := by rw [h.width]; have := h.size; omega
  have w : f m+d ≤ Y.n := by
    rw [b.width,← add_on b.linear (Nat.le_refl _)]
    exact b.mono.monotone l
  obtain ⟨Z,t,u⟩ := Ins.build s w a.before
  have v : push m d m = m+d := push_at _ _
  have r := h.rebase.comp (b.later (by rw [v];omega) (by rwa [v]))
  rw [commute_linear a.mono a.linear] at r
  have z : Y = Z := r.unique (a.comp t.rebase) (by
    change Same Y Z (push (f m) d (f m)); rw [push_at]; exact u.symm)
  rw [z]; exact t

theorem Ins.middle (a : Ins A B m d) (b : Ins C D m d)
    (p : Same B D (m+d)) (t : Same A C A.n) :
    Same B D B.n := by
  rw [a.width]; exact a.cmp b p t a.size

theorem Rebase.keep_cut (a : Rebase A B f m) (d : Nat) (w : m+d ≤ A.n) :
    Rebase (A.take (m+d)) (B.take (f m+d)) f m := by
  have z := a.trim (by omega) w
  rwa [add_on a.linear (Nat.le_refl _)] at z

theorem Rebase.lift_cut (a : Rebase A B f m) (d : Nat) (w : m+d ≤ A.n)
    (t : Same A C (m+d)) (c : m+d ≤ C.n) :
    Rebase (C.take (m+d)) (B.take (f m+d)) f m := by
  have z := a.keep_cut d w
  have eq : A.take (m+d) = C.take (m+d) :=
    ((take_same _ _).trans (t.trans (take_same _ _).symm)).eq (Nat.min_eq_left w) (Nat.min_eq_left c)
  rwa [← eq]

end Table

end OmegaY.Normalization.Scale
