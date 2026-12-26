import ScaleRobust

/-!
Simultaneous insertions. The cut just after the new root must advance, whereas a cut at the root itself does not advance.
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
variable {N M' : Addr}
local notation "π₁" => push r 1
local notation "ρ₁" => push (r+1) 1

theorem Clone.change (h : Clone S T r K) (l : r < m) (_a : m ≤ S.n)
    (b : m ≤ A.n) (s : Same A S m) :
    ∃ B, Clone A B r K ∧ Same B T (π₁ m) := by
  obtain ⟨B,j,z⟩ := h.moved.change (Nat.le_trans l b) (s.restrict l)
  have m' : π₁ (r+1) = r+1+1 := push_right (Nat.le_succ _)
  have u := j.same_tail h.moved z s l
  rw [m'] at z
  have w := Nat.lt_succ_self (r+1)
  exact ⟨B,⟨j,(z.restrict (Nat.le_succ _)).trans (h.same.trans (s.symm.restrict l)),
    (z w).mpr h.link,fun e => h.cap ((z w).mp e)⟩,u⟩
theorem Clone.within (h : Clone A B r K) (z : X K a (a+d)) :
    Within X B (π₁) a d := by
  intro k i l b
  rcases l.push_cases with rfl|⟨rfl,t,w⟩
  · exact (lt_irrefl _ (lt b)).elim
  obtain rfl : i = a := by omega
  rw [push_at] at b
  exact ⟨_,z,(h.cap b).trans (map_up h.moved.mono _)⟩

theorem Clone.clear (h : Clone A B r K) (t : r = L.q → K < L) : Clear B (π₁) L := by
  apply Clear.of_group h.moved.mono
  intro g l b u
  rcases l.push_cases with e|⟨e,a,z⟩
  · exact (lt b).ne e
  have j : g.q = r := by omega
  rw [e,push_at,j] at b
  exact (t e.symm).not_ge ((u.iff_le h.moved.mono (valid h.link)).mp
    ((h.cap b).trans (map_up h.moved.mono _)))

theorem Clone.cut (h : Clone A B r K) (a : Cap A t L c) :
    Cap B (π₁ t) (L.map (π₁)) (ρ₁ c) := by
  have l := a.valid
  rcases le_or_gt r t with e|e
  · rw [push_right (show r+1 ≤ c by omega),← push_right (show r ≤ c by omega)]
    exact a.mapped h.moved ((linear_shift _ _).sub e)
  rw [push_left e]
  have cc : c ≤ ρ₁ c := by unfold push; split <;> omega
  refine ⟨l.trans_le cc,?_⟩
  intro k i j v u w b
  rcases lt_or_ge j (r+1) with y|y
  · obtain ⟨g,p⟩ := a.check (cc.trans v) u (by
      rw [push_left (show c < r+1 by omega)] at w;exact w) ((h.same y).mp b)
    exact ⟨g,p.trans (map_up h.moved.mono _)⟩
  have j' : π₁ (j-1) = j := by rw [push_right (by omega : r ≤ j-1)];omega
  have z : c ≤ j-1 := by unfold push at v;split at v <;> omega
  rw [← j'] at b
  have ix := lt b
  have o := Group.pushPull r 1 i
  have it : pull r 1 i < j-1 := by
    rw [j'] at ix
    unfold push at w;unfold pull;split at w <;> split <;> omega
  obtain ⟨_,q,g,m⟩ := h.moved.packed.back (h.moved.below (bound b)) it o b
  have il : pull r 1 i < c := by unfold push at w;unfold pull;split at w <;> split <;> omega
  have ti : t ≤ pull r 1 i := by unfold pull;split <;> omega
  obtain ⟨a',b'⟩ := a.check z ti il g
  exact ⟨by unfold pull at a';split at a' <;> omega,m.trans ((Addr.strict h.moved.mono).monotone b')⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Clone.clear
#print axioms OmegaY.Normalization.Scale.Table.Clone.cut
