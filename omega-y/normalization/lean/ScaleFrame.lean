import ScaleClear

/-!
Transport of a moved block to a new background. Only the last group of the background has to satisfy an additional bound.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
def Within (X B : Table) (f : ℕ → ℕ) (a d : ℕ) :=
  ∀ ⦃g i⦄, Group f a i → B g i (f a) → X.Covered f a (a+d) g

theorem Rebase.transport_anchor (c : Rebase X Y f (a+1)) (l : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d) (dpos : 0 < d)
    (old : Return X a (a+d)) : Return Y (f a) (f a+d) := by
  have ad : a+1 ≤ a+d := by omega
  intro k i e
  obtain ⟨j,b,o⟩ := select_group e.le
  unfold col
  rw [← l.add le_rfl,c.rel ad o]
  rcases b.eq_or_lt with rfl|g
  · exact ⟨fun u => ⟨.inr u,gap o ((pre (Nat.lt_succ_self _)).mp u)⟩,
      fun v => v.1.resolve_left (fun r => e.ne r.1)⟩
  rw [c.packed.member c.size g o]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_left' (old g)

theorem Rebase.transport_slide (h : Slide A X a d n) (b : Rebase A B f (a+1))
    (c : Rebase X Y f (a+1)) (l : Linear f a) (pre : Same Y B (f a+1))
    (gap : Within X B f a d) (hit : Touch X a (a+d)) (an : a < n)
    (na : n ≤ A.n) (nx : n+d ≤ X.n)
    (orig : Same X A (a+1)) : Slide B Y (f a) d (f n) := by
  have old : Return X a (a+d) := fun ⦃_ _⦄ u =>
    (orig (Nat.lt_succ_self _)).trans (h.late an le_rfl u).symm
  have earlier := c.transport_anchor l pre gap (by have := hit.lt;omega) old
  have g : Touch Y (f a) (f a+d) := by rw [← l.add le_rfl];exact hit.map c.injects
  have init := (earlier.anchor g).start.source pre.symm
  have j := h.join c.packed (by intro i q; unfold push;split <;> omega)
  rw [← l.commute b.mono] at j
  have k : n-1+1 = n := by omega
  have s := (b.packed.restrict (by omega : n-1+1 ≤ A.n)).cancel_tail
    (j.restrict k.le) l (linear_shift _ _) (by omega : a ≤ n-1) init
  rw [← l.succ (by omega : a ≤ n-1),k] at s
  exact s

theorem commute_up (l : Linear f a) (m : StrictMono f) (d i : ℕ) :
    f (push a d i) = push (f a) d (f i) :=
  congrFun (l.commute m d).symm i

theorem commute_map (l : Linear f a) (m : StrictMono f) (d : ℕ) (K : Addr) :
    (K.map (push a d)).map f = (K.map f).map (push (f a) d) := by
  rw [Addr.map_map,Addr.map_map,l.commute m d]

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Rebase.transport_slide
