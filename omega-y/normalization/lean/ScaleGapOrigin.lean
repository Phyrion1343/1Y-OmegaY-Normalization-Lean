import ScaleCap

/-!
A new bit inside a replicated group comes from strictly below the old peak.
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
theorem copied_gap {p : Peak S x K y} (v : Virtual p V) (a : Ins V T m d)
    (t : T g i (twice y (x-y) m d r))
    (u : Group (twice y (x-y) m d) r i) :
    r = y ∧ ∃ h, Loc S y h ∧ h < K ∧ g ≤ h.map (twice y (x-y) m d) := by
  obtain ⟨b,k,rfl,rfl,z⟩ := a.old t
  obtain ⟨j,o,s⟩ := Group.factor u (pushMono m d)
  obtain rfl := s.unique (Group.last (pushMono m d) k)
  have w := lt z
  have e := (o.push_cases.resolve_left w.ne).1
  subst r
  obtain ⟨h,l,c,r⟩ := v.gap o z
  exact ⟨rfl,h,l,c,by rw [twice,← Addr.map_map];exact (shiftMono _ _).monotone r⟩

theorem pull_witness (p : Peak S x K y) (b : p.down g a j) : ∃ t, S g a t := by
  have l := bound b
  rw [p.down_n] at l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with z|z
  · subst j
    rcases Nat.lt_or_ge a y with r|r
    · exact ⟨y,(p.left_iff r).mp b⟩
    · exact ⟨x,((p.right_iff r).mp b).1⟩
  · exact ⟨j,(p.down_same z).mp b⟩

theorem copied_witness (p : Peak S x K y)
    (t : Same T p.down (x+1)) (l : y ≤ a) (u : a < x)
    (h : Slide B T y (x-y) (x+e+1)) (w : T.n = x+e+(x-y)+1)
    (b : T g a j) : ∃ z, S g a z := by
  rcases Nat.lt_or_ge j (x+1) with g'|g'
  · exact pull_witness p ((t g').mp b)
  have s := bound b
  have v : y < j-(x-y) := by omega
  rw [show j = push y (x-y) (j-(x-y)) by rw [push_right (Nat.le_of_lt v)]; omega] at b
  have r := Slide.middle h (by omega : j-(x-y) < x+e+1) v l
    (by omega : a < y+(x-y)) b
  rw [Nat.add_sub_of_le (Nat.le_trans l (Nat.le_of_lt u))] at r
  exact pull_witness p ((t (Nat.lt_succ_self _)).mp r)

theorem Virtual.witness {p : Peak S x K y} (v : Virtual p V)
    (l : a < y) (b : V g a j) : ∃ z, S g a z := by
  rcases Nat.lt_or_ge j (x+1) with g'|g'
  · exact pull_witness p ((v.start g').mp b)
  have w := v.width
  have s := bound b
  have yx := p.left
  have q := Slide.early (h:=g) v.packed (by omega : j-(x-y) < x+1) l
  rw [push_right (by omega : y ≤ j-(x-y)),Nat.sub_add_cancel (by omega : x-y ≤ j)] at q
  exact ⟨_,q.mp b⟩

end Table

end OmegaY.Normalization.Scale
