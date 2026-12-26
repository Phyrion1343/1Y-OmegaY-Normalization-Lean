import ScaleUpper

/-!
The projected prefix either strictly dominates the controller in all the required tests, or differs from the input by a virtual repetition.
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
theorem Slice.exact_hit {p : Peak F x K y} (h : Slice p X D Y a d)
    (t : X (K.map (μ)) (μ y) (x+d)) : Slide F X a d (x+1) := by
  have u := h.ceil.peak (.push h.cut d) p
  rw [h.fx] at u
  have e : Dom (col Y (x+d)) (col X (x+d)) (x+d) := by
    intro i g l b c
    change Y g i (x+d) at b
    rcases lt_trichotomy i (μ y) with z|rfl|z
    · exact (c ((branch t z (u.high b).1).mpr ((h.end' h.fy).mpr
        ((branch u.bit z (u.high b).1).mp b)))).elim
    · exact (c (Table.lower t ((h.end'.loc l).mpr (loc b)) (u.high b).1)).elim
    exact (c ((h.right z).mp ((h.interval.right z).mpr b))).elim
  exact h.ceil.target (h.end'.column (h.below.antisymm e)).symm
    (fun _ u => Nat.lt_succ_of_le ((h.ceil.strict.monotone (Nat.le_of_lt_succ u)).trans_eq h.fx))

def Repeated (F X : Table) (a d : Nat) :=
  ∃ m K n Z, ∃ p : Peak F m K a, F.n = m+1 ∧ X.n = F.n+d ∧
    Tiles p.down Z a m n ∧ Same X Z (a+d+1) ∧ a+d = border m a n ∧ Slide F X a d F.n

def Powered (F X : Table) (a d : Nat) := Controlled F X a d ∨ Repeated F X a d

namespace Mismatch
variable {p : Peak G m K a}
local notation "δ" => ((n+1)*(m-a))

theorem powered (h : Mismatch p X Z x n) (b : Touch p.down a m) (v : Local X G x)
    {u : Peak F x J y} (t : Slice u X D Y a δ) (s : Same F X x)
    (l : Short X x F x x) (o : Ordered F) :
    Powered F X a δ := by
  have pre : Same X Z (a+δ+1) := h.prior.symm.restrict (Nat.add_lt_add_right h.first _)
  have left := t.left
  have origin := h.origin
  have tiles := h.tiles.lower _ (Nat.le_succ _)
  rcases v.reach s l o left with e|e
  · subst G
    have eq : m = x := by omega
    subst x
    obtain ⟨rfl,rfl⟩ := p.unique u
    have low : ¬ X K a (a+δ) := fun z =>
      (lt_irrefl K) (p.edge_iff.mp ((h.seam le_rfl).mp z)).2
    have hit := (t.hit (fun _ z => low (Table.lower z
      ((t.pre.loc (Nat.lt_succ_self _)).mpr (loc p.bit)) (Addr.lip_le a K)))).resolve_right
      (fun g => low g.2.2.1)
    exact .inr ⟨_,_,_,_,p,left,by rw [t.width,left];omega,tiles,pre,h.border_eq,
      by rw [left];exact t.exact_hit hit⟩
  obtain ⟨c,z,j',w⟩ := h.uses b u s l
  have l' := h.last
  have r' := Supply.of_desc (p:=u) e (by omega)
      ((s.trans (h.same.restrict h.last)).restrict j') left w
  exact .inl (r'.controlled p origin z (by omega)
    (by rw [h.width];have := h.first;omega) h.border_eq tiles pre)
end Mismatch

theorem Plan.powered {g : Gate A} (p : Plan g) : Powered p.F g.X g.a g.d :=
  g.clash.powered p.active g.reachable p.slice p.same p.higher p.ordered

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.powered
