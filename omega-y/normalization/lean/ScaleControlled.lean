import ScalePin

/-!
The controller bounds every prescribed child and the bound is stable under arbitrary background changes.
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
def Holds (F X : Table) (a d : Nat) :=
  ∀ ⦃U E : Table⦄, Goes U F → E.n = U.n+d → Same E X (a+d+1) →
    Slide U E a d U.n → E.rho < F.rho

/-- The upper bound continues to hold after any changes up to and
including a. Columns after the changed anchor remain consecutive. -/
def Controlled (F X : Table) (a d : Nat) :=
  ∀ ⦃B W : Table⦄ ⦃f : ℕ → ℕ⦄, Rebase F B f (a+1) → Rebase X W f (a+1) →
    Linear f a → Same B W (f (a+1)) → Holds B W (f a) d

theorem Controlled.base (h : Controlled F X a d) (l : a < F.n) (v : a < X.n)
    (s : Same F X (a+1)) : Holds F X a d :=
  h (Rebase.one l) (Rebase.one v) (by intro i t; change i = a+(i-a); omega) s

theorem Controlled.change (h : Controlled F X a d)
    (b : Rebase F B f (a+1)) (w : Rebase X W f (a+1))
    (l : Linear f a) : Controlled B W (f a) d := by
  intro U E g v z m s
  have y := l.succ (Nat.le_refl _)
  rw [← y] at v z s
  exact h (b.comp v) (w.comp z) (l.comp m) s

/-- A concrete sufficient condition for the upper bound (22). No row
condition is imposed on a change of background in this theorem. -/
theorem Supply.via (cap : Supply F G c) (p : Peak G x K a) (w : G.n = x+1)
    (ac : a < c) (cx : c ≤ x) (xr : a+d < X.n) 
    (t : Tiles p.down Z a x n) (pre : Route X Z a d (border x a n)) : Controlled F X a d := by
  intro B W f b q l s U E u ew start sl
  have wide := cap.before
  obtain ⟨H,gh,bh⟩ := (b.later ac (Nat.le_of_lt wide)).change cap.size cap.same.symm
  have cap' := cap.change (b.later ac (Nat.le_of_lt wide)) gh bh.symm
  obtain ⟨T,j,i,ut,tu,small⟩ := cap'.append u
  let g := push (f c) j ∘ f
  have gt : Rebase G T g c := gh.comp i.rebase
  have before : ∀ v, v < a+1 → f v = g v := by
    intro v h
    exact (push_left (b.mono (by omega : v < c))).symm
  have fa := before a (Nat.lt_succ_self _)
  have p' := gt.peak cx p
  have wt := gt.end_eq cx w
  have ax : f (a+1) ≤ f c := b.mono.monotone ac
  have tx : Same W T (f (a+1)) :=
    s.symm.trans ((bh.symm.restrict ax).trans (i.same.symm.restrict ax))
  have x1 : f (a+1) ≤ g x :=
    Nat.le_trans ax (Nat.le_trans (by
      change f c ≤ push (f c) j (f c); rw [push_at]; omega : f c ≤ g c) (gt.mono.monotone cx))
  have upper : U.n ≤ g x := Nat.le_trans ut (by
    have h := gt.mono.monotone cx
    change push (f c) j (f c) ≤ g x at h
    rwa [push_at] at h)
  obtain ⟨Y,bld,len⟩ := p'.build (n+1)
  have z : border (g x) (g a) n < Y.n := by
    rw [len]; exact Nat.lt_succ_of_lt (border_strict p'.left (Nat.lt_succ_self _))
  have same : Same Y T (g x) := (bld.start.restrict (Nat.le_succ _)).trans p'.down_same
  have pin := tiles_map p p' t (bld.lower _ (Nat.le_succ n)) gt.injects z
    q l xr pre before (tx.trans (same.symm.restrict x1))

  have sl' : Slide p'.down Y (f a) ((n+1)*(g x-g a)) U.n := by
    have z' := (bld.block (n+1) (Nat.le_refl _)).restrict (Nat.le_succ_of_le upper)
    exact Eq.mp (congrArg (fun v => Slide p'.down Y v ((n+1)*(g x-g a)) U.n) fa.symm) z'
  have ub : f a < U.n := Nat.lt_of_lt_of_le (b.mono ac) (u.start cap'.before).1
  have v := pin.use start sl sl' (tu.symm.trans (p'.down_same.symm.restrict upper))
    ew (by rw [len]; unfold border; omega) ub
  exact lt_trans (lt_of_le_of_lt v.le
    (bld.small wt (by omega : Y.n ≤ border (g x) (g a) (n+1)+1) (Same.refl _ _))) small

theorem Supply.controlled (cap : Supply F G c) (p : Peak G x K a) (w : G.n = x+1)
    (ac : a < c) (cx : c ≤ x) (xr : a+d < X.n) (eq : a+d = border x a n)
    (t : Tiles p.down Z a x n) (pre : Same X Z (a+d+1)) : Controlled F X a d :=
  cap.via p w ac cx xr t (Route.ident eq pre)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Supply.controlled
