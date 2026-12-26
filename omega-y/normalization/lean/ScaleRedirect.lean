import ScaleRearFunds

/-!
Returning late children through entire deleted subtrees.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}
variable {w : Gate A} {plan : Plan w}
theorem Ins.left_strong (z : Ins A B a x) (l : i < a)
    (v : h.allowed A i) : Strong B i h (push a x t) ↔ Strong A i h t := by
  have p := z.strong_bar (i:=i) (h:=h) (t:=t)
  rwa [push_left l,Bar.left_map v l] at p

theorem Ins.left_branch (z : Ins A B a x) (l : i < a) :
    Child B i (push a x t) ↔ Child A i t := by
  have p := z.child (i:=i) (t:=t)
  rwa [push_left l] at p

theorem Division.early_child (v' : Division A B c K j) (e : i ≤ c)
    (u : h.allowed A i) (y : Child B i (b+1)) (g : Strong B i h (b+1))
    (s : c < b) : j < b ∧ Child A i b ∧ Strong A i h b := by
  have w : j < b :=
    Nat.lt_of_not_le (fun f => y.last (Nat.lt_succ_of_le e) (v'.path s f))
  obtain ⟨X,m,n⟩ := v'.skipped
  have l := v'.left
  have t : c+1 ≤ b-(j-c) := by omega
  have a : push (c+1) (j-c) (b-(j-c)) = b := by rw [push_right t];omega
  have z : push (c+1) (j+1-c) (b-(j-c)) = b+1 := by rw [push_right t];omega
  have p := Nat.lt_succ_of_le e
  rw [← z] at g y
  refine ⟨w,?_⟩
  rw [← a]
  have q := Bar.change_allowed u m.same.symm p
  exact ⟨(m.left_branch p).mpr ((n.left_branch p).mp y),
    (m.left_strong p q).mpr ((n.left_strong p q).mp g)⟩

namespace Assembly
variable (a' : Assembly plan S F B c)
include a'
local notation "gap" => F.n-(c+1)

theorem bring (e : F.n ≤ j) (v : Child B i j) (l : i ≤ w.a) (h' : Strong B i h j)
    (u : h.allowed B i) : i ≤ c ∧ Child S i (j-gap) ∧ Strong S i h (j-gap) := by
  have r := w.cut
  have y := a'.width.1
  have ic : i ≤ c :=
    Nat.le_of_not_lt (fun t => a'.free t (by omega) e v.path)
  have f := Nat.lt_succ_of_le ic
  have m := a'.paste.size
  have g : push (c+1) (gap) (j-(gap)) = j := by
    rw [push_right (by omega : c+1 ≤ j-(gap))];omega
  have ok := Bar.change_allowed u a'.paste.ins.same.symm f
  exact ⟨ic,(a'.paste.ins.left_branch f).mp (by rw [g];exact v),
    (a'.paste.ins.left_strong f ok).mp (by rw [g];exact h')⟩
end Assembly

end Table

end OmegaY.Normalization.Scale
