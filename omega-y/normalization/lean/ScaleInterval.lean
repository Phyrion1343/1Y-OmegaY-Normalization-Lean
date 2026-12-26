import ScaleGate

/-!
The rightmost change in an inverse projection and the exact part strictly to its right.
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
structure Diff (D X : Table) (x i : ℕ) : Prop where
  lt' : i < x
  bit : ∃ h, X h i x ∧ ¬D h i x
  right : ∀ ⦃t⦄, i < t → ∀ {h}, D h t x ↔ X h t x

theorem Short.diff (v : Short D x X x x) : ∃ i, Diff D X x i := by
  obtain ⟨i,h,l,u,z,b⟩ := v.witness
  refine ⟨i,l,⟨h,u,z⟩,?_⟩
  intro t m g
  by_cases j : t < x
  · exact b t m j g
  exact iff_of_false (fun a => j (lt a)) (fun a => j (lt a))

theorem Diff.mono (v : Diff D X x i) (s : Same D X x) (b : D h i x) : X h i x := by
  obtain ⟨g,p,q⟩ := v.bit
  rcases le_total h g with l|l
  · exact lower p ((s.loc v.lt').mp (loc b)) l
  exact (q (lower b ((s.loc v.lt').mpr (loc p)) l)).elim

namespace Slice

theorem fx (u : Slice p X D Y a d) : μ x = x+d := push_right u.cut.le
theorem slide (u : Slice p X D Y a d) : Slide A X a d x :=
  (u.ceil.restrict (Nat.le_succ _)).target u.end'.symm (fun _ l => (u.ceil.strict l).trans_eq u.fx)
theorem anchor (u : Slice p X D Y a d) : a+d < x+d := Nat.add_lt_add_right u.cut _
theorem fy (u : Slice p X D Y a d) : μ y < x+d := (u.ceil.strict p.left).trans_eq u.fx

theorem interval (u : Slice p X D Y a d) : Diff D Y (x+d) (μ y) := by
  have e := u.start.trans u.end'
  rw [← u.fx] at e ⊢
  refine ⟨u.ceil.strict p.left,⟨_,u.ceil.carry (Nat.lt_succ_self _) p.bit,fun b =>
    (lt_irrefl K) (p.edge_iff.mp (u.floor.reflect (Nat.lt_succ_self _) b)).2⟩,?_⟩
  intro i y' g
  by_cases k : i < μ x
  · obtain ⟨j,v,o⟩ := Single.push u.cut d k
    have j' := u.ceil.strict.lt_iff_lt.mp (y'.trans_le o.cap)
    exact u.floor.agree_at u.ceil e v o (fun _ => p.far_iff j')
  exact iff_of_false (fun q => k (lt q)) (fun q => k (lt q))

theorem changed (u : Slice p X D Y a d) (v : Diff D X (x+d) i) : i ≤ μ y := by
  by_contra! b
  obtain ⟨h,l,z⟩ := v.bit
  obtain ⟨j,g,m,_,t,q⟩ := u.below v.lt' l (fun s => z ((u.interval.right b).mpr s))
  exact q ((v.right m).mp ((u.interval.right (b.trans m)).mpr t))

theorem right (u : Slice p X D Y a d) (l : μ y < i) : D h i (x+d) ↔ X h i (x+d) := by
  obtain ⟨_,g⟩ := Short.diff u.above
  exact g.right ((u.changed g).trans_lt l)

theorem lower (u : Slice p X D Y a d) (l : μ y ≤ i) (b : D h i (x+d)) : X h i (x+d) := by
  obtain ⟨_,g⟩ := Short.diff u.above
  rcases ((u.changed g).trans l).eq_or_lt with rfl|t
  · exact g.mono u.start b
  exact (g.right t).mp b

theorem upper (u : Slice p X D Y a d) (l : μ y ≤ i) (b : X h i (x+d)) : Y h i (x+d) := by
  by_contra z
  obtain ⟨j,g,t,_,w,q⟩ := u.below (lt b) b z
  exact q ((u.right (l.trans_lt t)).mp ((u.interval.right (l.trans_lt t)).mpr w))

theorem image (u : Slice p X D Y a d) (l : y ≤ i) (b : p.down h i x) :
    X (h.map (μ)) (μ i) (x+d) := by
  apply u.lower (u.ceil.strict.monotone l)
  rw [← u.fx]
  exact u.floor.carry (Nat.lt_succ_self _) b

theorem at_root (u : Slice p X D Y a d) (b : X h (μ y) (x+d))
    (z : ¬ D h (μ y) (x+d)) : Round (μ) h K := by
  have w := u.upper le_rfl b
  have locY := loc w
  rw [← u.fx] at w z
  have E := u.start.trans u.end'
  obtain ⟨g,v,r⟩ := u.ceil.round (Nat.lt_succ_of_lt p.left) locY
  have gK := ((r.iff_le u.ceil.strict (valid p.bit)).mp
    ((u.ceil.peak (.push u.cut d) p).high w).1)
  rcases gK.eq_or_lt with rfl|l
  · exact r
  exact (z ((u.floor.member (Nat.lt_succ_self _) p.left (Group.last u.ceil.strict y)).mpr
    ⟨.self ((E.loc u.fy).mpr locY),g,p.edge_iff.mpr ⟨v,l⟩,r.cap⟩)).elim

end Slice

end Table

end OmegaY.Normalization.Scale
