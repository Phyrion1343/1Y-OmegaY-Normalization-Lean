import ScaleLip

/-!
The change occurs at the mapped position unless the anchor connection reaches the previous common threshold.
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
theorem Filled.limit (e : Filled X a d) (l : Loc X a K) (v : a ≤ i)
    (t : X g i (a+d)) (u : K.lip a ≤ g) : X (K.lip a) a (a+d) := by
  obtain ⟨b,r,q⟩ := e v t
  have j : K.lip a ≤ b := by
    by_contra! y
    rcases Addr.lip_cases (h:=K) (a:=a) with z|⟨P,k,rfl,z⟩
    · exact (Addr.old_below l.valid (valid r) l.root l.pos (y.trans_eq z) (d:=d)).not_ge (u.trans q)
    rw [z] at y u
    have m := shiftMono a d y
    rw [map_left l.valid.1 l.valid.2.1] at m
    exact m.not_ge (u.trans q)
  exact lower r (l.lip (fun c => (Addr.lt_sky (pos r)).not_ge (c.ge.trans j))) j

namespace Slice
theorem stop (s : Slice p X D Y a d)
    (z : y = a → ¬ X (K.lip a) a (a+d)) : StopBelow A X (μ) y K := by
  intro g i o b
  rcases o.push_cases with rfl|⟨rfl,l,_⟩
  · exact (lt_irrefl _ (lt b)).elim
  rw [push_at] at b
  exact s.slide.before_lip s.cut (loc p.bit) b (lt_of_not_ge fun t =>
    z rfl (s.filled.limit ((s.pre.loc (Nat.lt_succ_self _)).mpr (loc p.bit)) l b t))

theorem root_left (s : Slice p X D Y a d)
    (z : y = a → ¬ X (K.lip a) a (a+d)) (l : i < μ y) :
    D g i (x+d) ↔ X g i (μ y) := by
  have j := s.fy
  have b := (s.floor.restrict (Nat.le_succ _)).source p.down_same.symm
  have t := Group.pushPull a d i
  have e := pull_le_iff.mpr l.le
  rw [← s.fx]
  rcases e.eq_or_lt with m|m
  · rw [m] at t
    rw [s.floor.member (Nat.lt_succ_self _) p.left t,Foot.same s.start j]
    constructor
    · exact fun v => v.1.resolve_left (fun y => l.ne y.1)
    intro v
    obtain ⟨h,o,r,w⟩ := s.stop z t v
    exact ⟨.inr v,h,p.edge_iff.mpr ⟨o,r⟩,w⟩
  rw [← s.start j,s.floor.member (Nat.lt_succ_self _) (m.trans p.left) t,b.member p.left m t]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_left' (p.left_iff m)

theorem pivot (s : Slice p X D Y a d) (z : y = a → ¬ X (K.lip a) a (a+d))
    (v : Diff D X (x+d) i) : i = μ y := by
  refine (s.changed v).eq_or_lt.resolve_right ?_
  intro t
  obtain ⟨h,b,c⟩ := v.bit
  obtain ⟨_,_,f,w,y',m⟩ := s.ordered s.fy t b (fun r' => c ((s.root_left z t).mpr r'))
  exact m ((v.right f).mp ((s.root_left z w).mpr y'))

theorem ordinary (s : Slice p X D Y a d) (z : y = a → ¬ X (K.lip a) a (a+d)) :
    ∃ h, X h (μ y) (x+d) ∧ Round (μ) h K := by
  obtain ⟨i,q⟩ := Short.diff s.above
  obtain rfl := (s.pivot z q).symm
  obtain ⟨h,b,c⟩ := q.bit
  exact ⟨_,b,s.at_root b c⟩
end Slice

end Table

end OmegaY.Normalization.Scale
