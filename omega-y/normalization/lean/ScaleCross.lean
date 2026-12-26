import ScaleInserted

/-!
If the rightmost strict change is inside the gap, orderedness forces the column to reach the common threshold at the left anchor.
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
variable {p : Peak A x K y}
namespace Slice

theorem use_height (b : X K a j) (e : X g i j) (l : a ≤ i) (z : K ≤ g) : X K i j :=
  Table.lower e ((localize e ((le b).trans l) z).mpr (root b)) z

variable {p₀ : Peak A x K a}

theorem through (s : Slice p₀ X D Y a d) (w : X.Foot (K.lip a) b (a+d))
    (l : a ≤ i) (u : X g i b) (z : g < K.lip a) : D g i (x+d) := by
  have q : X g i (a+d) := by
    rcases w with ⟨rfl,_⟩|h
    · exact u
    exact trans u h z.le
  obtain ⟨k,e,y,v⟩ := s.slide.before_lip s.cut (loc p₀.bit) q z
  have o := Group.pushPull a d i
  rw [pull_gap l (lt q).le] at o
  rw [← s.fx,s.floor.member (Nat.lt_succ_self _) s.cut o,push_at]
  exact ⟨.inr ((s.start s.anchor).mpr q),k,p₀.edge_iff.mpr ⟨e,y⟩,v⟩

theorem cross (s : Slice p₀ X D Y a d) (e : Diff D X (x+d) i) (l : a ≤ i)
    (h : X (K.lip a) a b) (w : X.Foot (K.lip a) b (a+d)) (ib : i < b) :
    X (K.lip a) a (x+d) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    obtain ⟨k,c,v⟩ := e.bit
    by_cases j : X k i b
    · have z : K.lip a ≤ k := le_of_not_gt fun u => v (s.through w l j u)
      have t := use_height h j l z
      have q := Table.lower c (loc t) z
      rcases l.eq_or_lt with rfl|l'
      · exact q
      exact trans ((branch t l' le_rfl).mp h) q
    obtain ⟨m,g,im,mb,f,u⟩ := s.ordered (w.le.trans_lt s.anchor) ib c j
    have z := use_height h f (l.trans im.le) (le_of_not_gt fun y =>
      u ((e.right im).mp (s.through w (l.trans im.le) f y)))
    exact ih m mb ((branch z (l.trans_lt im) le_rfl).mp h)
      (Foot.trans (.inr z) w) im

theorem low_left (s : Slice p₀ X D Y a d) (l : i < a) :
    D g i (x+d) ↔ X g i a := by
  rw [s.floor.late (Nat.lt_succ_self _) s.cut.le l,p₀.left_iff l]
  exact (s.pre (Nat.lt_succ_self _)).symm

theorem low_at (s : Slice p₀ X D Y a d) (v : Diff D X (x+d) i) : a ≤ i := by
  by_contra! l
  obtain ⟨_,b,e⟩ := v.bit
  have ax := (Nat.le_add_right a d).trans_lt s.anchor
  obtain ⟨_,_,e',q,t,z⟩ := s.ordered ax l b (fun a' => e ((s.low_left l).mpr a'))
  exact z ((v.right e').mp ((s.low_left q).mpr t))

theorem cross_or_round (s : Slice p₀ X D Y a d) (v : X (K.lip a) a (a+d)) :
    (X (K.lip a) a (x+d) ∧ ∀ g, X g (a+d) (x+d) ↔ D g (a+d) (x+d)) ∨
    ∃ g, X g (a+d) (x+d) ∧ Round (μ) g K := by
  obtain ⟨i,q⟩ := Short.diff s.above
  have z := s.changed q
  rcases z.eq_or_lt with rfl|e
  · obtain ⟨g,u,b⟩ := q.bit
    exact .inr ⟨g,by rw [← push_at];exact u,s.at_root u b⟩
  rw [push_at] at e
  exact .inl ⟨s.cross q (s.low_at q) v (.self (dest v)) e,fun _ => (q.right e).symm⟩
end Slice

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.cross_or_round
