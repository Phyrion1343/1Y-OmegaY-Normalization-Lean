import ScaleWindow

/-!
Exact projection through any common suffix satisfying the address and cut conditions.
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
theorem Scene.exact_projection {P : Scene b e} {p : Peak F x K y} {u : Peak X (x+d) L z}
    (t : Slice p X D Y P.a d) (power : Powered F X P.a d) (hit : Touch X P.a (P.a+d))
    (left : F = P.lhs) (right : X = P.rhs)
    (top : P.Supports X d) (eq : u.down = D)
    (safe : y = P.a → K.deg = 0 → X K P.a (P.a+d) → ¬ X K (P.a+d) (x+d) →
      P.Safe K) :
    P.B.rho = P.A.rho := by
  subst F;subst X
  apply compare_eq
  intro f B Y w
  exact t.equal_after u eq power w.left w.right w.lin w.same
    (w.refs top) (w.shield safe) hit

namespace Plan
variable {gate : Gate A} (p : Plan gate) {P₀ : Scene b e}

theorem supports (r : gate.a = P₀.a) (s : gate.X = P₀.rhs)
    (bound : ∀ {k}, P₀.Used k → k ≤ gate.H.lip gate.a)
    (cut : gate.H.deg = 0 → gate.H.q < gate.a → P₀.Used gate.H → ∃ c, P₀.Guard gate.H c) :
    P₀.Supports gate.X gate.d := by
  have u : Same P₀.S gate.G (gate.a+1) := by
    have z : Same gate.X P₀.S (gate.a+1) := by rw [r,s];exact P₀.rightS
    exact z.symm.trans (gate.clash.same.restrict gate.root.left)
  apply Scene.Supports.roof (K:=gate.H)
  · rw [← r];exact (u.loc (Nat.lt_succ_self _)).mpr (Table.loc gate.root.bit)
  · intro k v l
    rw [← r] at v ⊢
    exact (gate.clash.seam le_rfl).mpr
      (gate.root.edge_iff.mpr ⟨(u.loc (Nat.lt_succ_self _)).mp v,l⟩)
  · rw [← r];exact fun t => bound t
  · rw [← r];exact cut

theorem exact_suffix (r : gate.a = P₀.a) (f : p.F = P₀.lhs) (s : gate.X = P₀.rhs)
    (floor : p.old.down = p.D)
    (bound : ∀ {k}, P₀.Used k → k ≤ gate.H.lip gate.a)
    (cut : gate.H.deg = 0 → gate.H.q < gate.a → P₀.Used gate.H → ∃ c, P₀.Guard gate.H c)
    (safe : p.y = gate.a → p.K.deg = 0 → gate.X p.K gate.a gate.anchor →
      ¬ gate.X p.K gate.anchor gate.last → P₀.Safe p.K) :
    P₀.B.rho = P₀.A.rho := by
  have t := p.slice
  have w := p.powered
  have h : Touch gate.X gate.a (gate.a+gate.d) := gate.clash.root p.active
  rw [r] at t w h
  exact Scene.exact_projection t w h f s (supports r s bound cut) floor (by rw [← r];exact safe)

end Plan

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.exact_suffix
