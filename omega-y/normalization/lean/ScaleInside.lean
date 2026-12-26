import ScaleControlled

/-!
Interior endpoints: the controller dominates every child. This gives both bounds for the immediate projected interval.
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
variable {E : Table}
theorem Holds.inside (h : Holds A X a d)
    (p : Peak A x K y) (w : A.n = x+1)
    (u : Peak X (x+d) L (push a d y)) (t : X.n = x+d+1)
    (ax : a < x) (ay : a ≤ y) (z : Slide p.down u.down a d (x+1)) :
    X.rho ≤ A.rho := by
  let f := push a d
  have fx : f x = x+d := push_right (Nat.le_of_lt ax)
  suffices ∀ (u' : Peak X (f x) L (f y)), X.n = f x+1 →
      Slide p.down u'.down a d (x+1) → X.rho ≤ A.rho by
    revert u
    rw [← fx]
    intro p' g
    exact this p' (by rwa [fx]) g
  intro u' t' z'
  have l : Linear f y := (linear_shift _ _).sub ay
  apply le_of_children
  intro E e
  obtain ⟨n,C,c,ec,j⟩ := u'.at_end t' e
  obtain ⟨U,b,r',B,r₀,b'⟩ := p.move w n
  have g := border_ge x y n
  have m : border (f x) (f y) n = border x y n+d :=
    (linear_border l p.left _).symm.trans (push_right (by omega : a ≤ border x y n))
  have v := e.same t'
  apply h b (by omega) (v.restrict (by omega))
  rw [r']
  apply Span.target (((r₀.exact p u' l z' c).restrict (Nat.le_succ _)).source b') j.symm
  intro i hi
  rw [← linear_border l p.left n]
  exact pushMono a d hi

theorem Holds.prefix (h : Holds A X a d) (b : Goes B A) (l : a < m) (r : m ≤ B.n)
    (e : E.n = m+d) (f : Same E X (a+d+1))
    (v : Slide B E a d m) : E.rho < A.rho := by
  have p := push_right (d:=d) l.le
  obtain ⟨D,w,s,t,_⟩ := Rebase.build_aux (by rw [p,e]) v ((linear_shift _ _).sub l.le) r
  rw [p] at s
  rw [push_right (l.le.trans r)] at w
  exact lt_of_le_of_lt (s.le (by omega) e) (h b w ((s.restrict (by omega)).trans f) t)

theorem Holds.seam (h : Holds A X a d)
    (p : Peak A x K y) (w : A.n = x+1)
    (u : Peak X (x+d) L z) (ax : a < x) (b : Slide p.down u.down a d (x+1)) :
    u.down.rho < A.rho := by
  obtain ⟨C,c,l,Y,v,g⟩ := p.move w 1
  have sl : x+1 ≤ C.n := by rw [l]; have := p.left; simp only [border,Nat.one_mul]; omega
  have same : Same C p.down (x+1) := (g.restrict (by omega)).trans v.start
  exact h.prefix c (by omega) sl (by rw [u.down_n];omega)
    (u.down_same.restrict (by omega)) (b.source same)

theorem Holds.inside_equal (h : Holds A X a d)
    (p : Peak A x K y) (w : A.n = x+1)
    (u : Peak X (x+d) L (push a d y)) (t : X.n = x+d+1)
    (ax : a < x) (ay : a ≤ y) (z : Slide p.down u.down a d (x+1)) :
    X.rho = A.rho := le_antisymm (h.inside p w u t ax ay z) (aligned_inside p u w t ay z)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Holds.inside_equal
