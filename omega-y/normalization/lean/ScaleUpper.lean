import ScaleOuterCycle

/-!
Outer endpoints by induction on the copy count. Joining the cases gives the complete immediate-interval theorem under a uniform controller.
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
theorem placed_le {p : Peak A x K y} {u : Peak X (x+d) L y}
    (av : A.n = x+1) (v : Virtual p V) (b : a < x)
    (z : Same Y u.down (x+d+1)) (yw : Y.n = V.n+d)
    (q : Peak Y (x+(x+d-y)) M (x+d))
    (low : Slide v.peak.down q.down a d V.n) (h : Holds A X a d) :
    Y.rho ≤ A.rho := by
  have keep : Holds V Y a d := by
    intro U E e t w j
    rw [v.equal av]
    exact h (v.shift_step av e) t (w.trans ((z.restrict (by omega)).trans
      (u.down_same.restrict (by omega)))) j
  have yt := p.left
  let f := push y (x-y)
  have eqx : x+(x+d-y) = f x+d := by
    change _ = push y (x-y) x+d
    rw [push_right (Nat.le_of_lt yt)]; omega
  have eqy : x+d = push a d (f y) := by
    rw [show f y = x from v.first,push_right (Nat.le_of_lt b)]
  have t : ∃ q' : Peak Y (f x+d) M (push a d (f y)),
      Slide v.peak.down q'.down a d V.n := by
    rw [← eqx,← eqy]; exact ⟨q,low⟩
  obtain ⟨q',low'⟩ := t
  have fx : V.n = f x+1 := v.last
  rw [fx] at low'
  have f₁ : x < f x := v.old_end
  have f₂ : a ≤ f y := by rw [show f y = x from v.first]; omega
  rw [← v.equal av]
  exact keep.inside (x:=f x) (y:=f y) v.peak fx q' (by omega) (by omega) f₂ low'

theorem Outer.upper (h : Outer A X a d) (ctrl : Controlled A X a d) :
    X.rho ≤ A.rho := by
  apply le_of_probes
  intro n
  induction n generalizing A X a with
  | zero =>
    obtain ⟨x,y,K,L,p,u,av,xw,b,l,pre,g,j,hit⟩ := h
    obtain ⟨W,w,_⟩ := u.virtual_exists
    rw [probe,(Opened.copy xw u w).eq.1]
    exact (ctrl.base (by omega) (by omega) pre).seam p av u b g
  | succ n ih =>
    obtain ⟨x,y,K,L,p,u,av,xw,b,l,pre,g,j,hit⟩ := h
    obtain ⟨V,v,_⟩ := p.virtual_exists
    obtain ⟨W,w,_⟩ := u.virtual_exists
    rw [probe,(Opened.copy xw u w).eq.2]
    obtain ⟨Y,z,c,yw⟩ := place_virtual p u v b g
    obtain ⟨_,q,low,t⟩ := placed_peak v c l b
    obtain ⟨r₀,r₁,o⟩ := place_outer av xw v w b l g pre j hit z c yw q t
    exact lt_of_lt_of_le (ih o (ctrl.change r₀ r₁ ((linear_shift _ _).sub l)))
      (placed_le av v b z yw q low (ctrl.base (by omega) (by omega) pre))

theorem Pattern.equal {p : Peak A x K y} {u : Peak X (x+d) L z}
    (h : Pattern p u a) (ctrl : Controlled A X a d) (hit : Touch X a (a+d)) :
    X.rho = A.rho := by
  refine le_antisymm ?_ h.lower
  have cut := h.cut
  have e : Touch u.down a (a+d) := by
    obtain ⟨g,t⟩ := hit
    exact ⟨g,(u.down_same (Nat.add_lt_add_right cut _)).mpr t⟩
  have ext : z = y → y ≤ a → X.rho ≤ A.rho := by
    intro v l
    subst z
    exact Outer.upper ⟨x,y,K,L,p,u,h.left,h.right,h.cut,l,h.pre.symm,h.lowered,
      fun q => by subst y;exact h.join rfl rfl,e⟩ ctrl
  rcases h.pos with rfl|⟨rfl,rfl⟩
  · rcases lt_or_ge y a with r|r
    · exact ext (push_left r) r.le
    exact (ctrl.base (cut.trans p.bound) ((Nat.le_add_right _ _).trans_lt hit.bound) h.pre.symm).inside
      p h.left u h.right cut r h.lowered
  exact ext rfl le_rfl

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Pattern.equal
#print axioms OmegaY.Normalization.Scale.Table.Outer.upper
