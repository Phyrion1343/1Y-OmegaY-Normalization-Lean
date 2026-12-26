import ScaleDrop

/-!
Removal of an unused segment from one virtual copy. An earlier root leaves two separate insertion sites.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {P : Addr} {i j k t r q x a z m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
namespace Ins
variable (h : Ins A B m d) (l : m ≤ x) (p : Peak A x P y)
variable (w : Virtual (h.peak l p) W)
include h l p w

theorem free_virtual : Free W m d := by
  have a := (h.down l p).free
  intro k i j u v s z
  have ww := w.width
  have b := bound z
  rcases Nat.lt_or_ge j (x+d+1) with t|t
  · exact a u v s ((w.start t).mp z)
  let r := push m d y
  let L := x+d-r
  have rx : r < x+d := (h.peak l p).left
  have e : r+L = x+d := Nat.add_sub_of_le (Nat.le_of_lt rx)
  have f : r < j-L := by omega
  have j' : j-L < x+d+1 := by change W.n = x+d+L+1 at ww; omega
  rw [show j = push r L (j-L) by rw [push_right f.le];omega] at z
  rcases lt_or_ge i r with c|c
  · have : r < m ∨ m+d ≤ r := no_gap _ _ _
    exact h.free u v (by omega) ((w.packed.early j' c).mp z)
  have z' : Group (push r L) r i := by
    have b' := Group.pushPull r L i
    rw [pull_gap c (by omega)] at b'
    exact b'
  have b' := (w.packed.back j' f z' z).1
  rw [push_at,e] at b'
  exact a u v (by omega) ((w.start (Nat.lt_succ_self _)).mp
    (b'.resolve_left (fun t => (show i ≠ x+d by omega) t.1)))

theorem first : ∃ Z, Ins Z W m d ∧ Same Z p.down (x+1) := by
  obtain ⟨Z,t⟩ := (h.free_virtual l p w).omit (by rw [w.width]; omega)
  refine ⟨Z,t,?_⟩
  intro k i j a
  have b := pushMono m d a
  rw [push_right (by omega : m ≤ x+1)] at b
  rw [← t.rel,← (h.down l p).rel]
  exact w.start (by omega)

theorem inside_virtual (a : m ≤ y) : ∃ V, Virtual p V ∧ Ins V W m d := by
  obtain ⟨V,t,s⟩ := h.first l p w
  have wy := push_right (d:=d) a
  have wx := push_right (d:=d) l
  have z := w.width
  have u := t.width
  rw [wy] at z
  have yx := p.left
  refine ⟨V,⟨by omega,s,?_⟩,t⟩
  apply cut_slide h.restricts t.restricts w.packed
  · intro j b
    unfold push; split <;> omega
  · intro i
    rw [wy]
    unfold push; repeat' split
    all_goals omega


theorem outside_first (a : y < m) :
    ∃ Z, Ins Z W m d ∧ Same Z p.down (x+1) ∧ Slide B Z y (x-y) (x+d+1) := by
  obtain ⟨Z,t,s⟩ := h.first l p w
  refine ⟨Z,t,s,?_⟩
  apply cut_slide (Restricts.refl B) t.restricts w.packed
  · exact fun _ b => b
  · intro i
    change push m d (push y (x-y) i) =
      push (push m d y) (x+d-push m d y) i
    rw [push_left a]
    unfold push; repeat' split
    all_goals omega


end Ins

namespace Ins
theorem outside_virtual (h : Ins A B m d) (l : m ≤ x) (p : Peak A x P y)
    (w : Virtual (h.peak l p) W) (a : y < m) :
    ∃ V Z, Virtual p V ∧ Ins Z W m d ∧ Ins V Z (m+(x-y)) d ∧
      Slide B Z y (x-y) (x+d+1) := by
  obtain ⟨Z,t,s,b⟩ := h.outside_first l p w a
  have ww := w.width
  rw [push_left a] at ww
  have zw := t.width
  obtain ⟨V,r⟩ := (slide_free_after b h.free a (by omega)).omit (by omega)
  have vw := r.width
  refine ⟨V,Z,⟨by omega,?_,?_⟩,t,r,b⟩
  · exact (r.same.symm.restrict (by omega)).trans s
  · apply cut_slide h.restricts r.restricts b
    · intro j u
      unfold push; split <;> omega
    · intro i
      unfold push; repeat' split
      all_goals omega

end Ins

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Ins.outside_virtual
