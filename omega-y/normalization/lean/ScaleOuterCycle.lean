import ScaleOuterMap

/-!
Commuting the two virtual copies preserves the moving anchor and the outer position.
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
theorem slide_cancel_self {p : Peak A x K a} {u : Peak X (x+d) L a} (w : Virtual u W)
    (h : Slide p.down u.down a d (x+1)) (r : Slide p.down Y a (x+d-a) (x+1))
    (link : u.down L a (a+d)) (pre : Same A X (a+1)) (z : Same Y u.down (x+d+1)) :
    Slide Y w.peak.down (a+(x+d-a)) d (x+(x+d-a)+1) := by
  have l := p.left
  have t := u.left
  have v : u.down.Return a (a+d) := by
    intro g i b
    exact (u.down_same t).trans ((pre (Nat.lt_succ_self _)).symm.trans
      ((p.down_same l).symm.trans (h.late (Nat.lt_succ_of_lt l) le_rfl b).symm))
  have q := (w.shift (Tiles.initial _ _ _)).bridge u link le_rfl v
  simp only [border,Nat.zero_mul,Nat.add_zero] at q
  have c : Same Y w.peak.down (x+d+1) :=
    z.trans (w.start.symm.trans (w.peak.down_same.symm.restrict w.old_end))
  have k := linear_shift a (x+d-a)
  have s := h.join w.lowered (by intro i j;unfold push;split <;> omega)
  rw [← k.commute w.lowered.strict] at s
  have j := r.cancel_tail s k (linear_shift _ _) l.le (by
    exact Eq.mp (congrArg (fun i => Slide Y w.peak.down i d (i+1)) w.first.symm) (q.source c))
  rw [push_right l.le] at j
  exact Eq.mp (congrArg (fun i => Slide Y w.peak.down i d (x+(x+d-a)+1)) (push_at a (x+d-a))) j

def Outer (A X : Table) (a d : Nat) : Prop :=
  ∃ x y K L, ∃ p : Peak A x K y, ∃ u : Peak X (x+d) L y,
    A.n = x+1 ∧ X.n = x+d+1 ∧ a < x ∧ y ≤ a ∧ Same A X (a+1) ∧
    Slide p.down u.down a d (x+1) ∧ (y = a → u.down L y (y+d)) ∧ Touch u.down a (a+d)

theorem place_outer {p : Peak A x K y} {u : Peak X (x+d) L y}
    (av : A.n = x+1) (xw : X.n = x+d+1)
    (v : Virtual p V) (w : Virtual u W)
    (b : a < x) (l : y ≤ a) (h : Slide p.down u.down a d (x+1))
    (pre : Same A X (a+1)) (join : y = a → u.down L y (y+d))
    (hit : Touch u.down a (a+d)) (z : Same Y u.down (x+d+1)) (c : Slide V Y a d V.n) (yw : Y.n = V.n+d)
    (q : Peak Y (x+(x+d-y)) M (x+d))
    (low : Slide p.down q.down y (x+d-y) (x+1)) :
    let f := push y (x+d-y)
    Rebase A Y f (a+1) ∧ Rebase X W f (a+1) ∧ Outer Y W (f a) d := by
  let e := x+d-y
  let f := push y e
  have av' : Slide A Y y e A.n := by
    rw [av]
    exact slide_earlier v.packed (by rw [← v.width]; exact c) l b
  have yv : Y.n = A.n+e := by rw [av,yw,v.width]; unfold e; omega
  have wx : W.n = X.n+e := by rw [xw,w.width]; unfold e; omega
  have r1 : Rebase A Y f (a+1) := slide_rebase av' yv (by omega) (by omega)
  have r2 : Rebase X W f (a+1) := slide_rebase (by rw [xw]; exact w.packed) wx
    (by omega) (by omega)
  have syw : Same Y W (x+d+1) := z.trans w.start.symm
  have old : Same Y W (f (y+1)) := by
    have t : f (y+1) = x+d+1 := by
      change push y e (y+1) = _
      rw [push_right (Nat.le_succ _)]; unfold e; omega
    rw [t]; exact syw
  have sa : Same Y W (f a+1) := by
    rw [← (linear_shift y e).succ l]
    exact (slide_rebase av' yv (Nat.lt_succ_self y) (by omega)).same_tail
      (slide_rebase (by rw [xw]; exact w.packed) wx (Nat.lt_succ_self y) (by omega)) old pre
      (Nat.succ_le_succ l)
  have fq : f a = a+e := push_right l
  have fx : f (x+d) = x+e+d := by
    change push y e (x+d) = _
    rw [push_right (by omega : y ≤ x+d)]; omega
  have fy : f y = x+d := w.first
  have qz : Same q.down u.down (x+d+1) :=
    (q.down_same.restrict (by omega)).trans z
  have z' : Slide q.down w.peak.down (a+e) d (x+e+1) := by
    rcases l.eq_or_lt with rfl|r
    · exact slide_cancel_self w h low (join rfl) pre qz
    have sw : Same q.down w.peak.down (a+e+1) := by
      rw [← fq]
      exact (q.down_same.restrict (by omega)).trans
        (sa.trans (w.peak.down_same.symm.restrict (show f a < f (x+d) from r2.mono (by omega))))
    exact slide_cancel h low w.lowered r b sw hit
  have pe : ∃ t : Peak W (f (x+d)) (L.map f) (f y),
      Slide q.down t.down (a+e) d (x+e+1) ∧
      (x+d = a+e → t.down (L.map f) (x+d) (x+d+d)) ∧ Touch t.down (a+e) (a+e+d) := by
    refine ⟨w.peak,z',?_,?_⟩
    · intro eq
      have gy : y = a := by unfold e at eq; omega
      have r := join gy
      have g : w.peak.down (L.map f) (f y) (f (y+d)) :=
        w.lowered.carry (bound r) r
      have g' : f (y+d) = x+d+d := ((linear_shift _ _).add le_rfl d).trans (congrArg (· + d) fy)
      exact Eq.mp (congrArg (fun i => w.peak.down (L.map f) i (x+d+d)) fy)
        (Eq.mp (congrArg (fun j => w.peak.down (L.map f) (f y) j) g') g)
    obtain ⟨g,b'⟩ := hit
    have t : w.peak.down (g.map f) (f a) (f (a+d)) := w.lowered.carry (bound b') b'
    have te : f (a+d) = a+e+d := ((linear_shift _ _).add l _).trans (congrArg (· + d) fq)
    rw [← te,← fq]
    exact ⟨_,t⟩
  rw [fx,fy] at pe
  obtain ⟨t,dn,jt⟩ := pe
  refine ⟨r1,r2,_,_,_,_,q,t,?_,?_,?_,?_,sa,?_,?_⟩
  · rw [yv,av];omega
  · rw [wx,xw];omega
  · rw [push_right l];omega
  · rw [push_right l];omega
  · rw [push_right l]; exact dn
  · rw [push_right l]; exact jt

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.place_outer
