import ScaleErase

/-!
Comparing the private parts in two consecutive copies, one occurrence at a time.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
theorem Ins.unique (a : Ins S A m d) (b : Ins S B m d) (u : Same A B (m+d)) :
    A = B := (a.cmp b u (Same.refl _ _) a.size).eq a.width b.width

/-- Two independent insertions, in the opposite order. -/
theorem Ins.flip (a : Ins T W m d) (b : Ins V T n e) (l : m ≤ n) :
    ∃ N, Ins V N m d ∧ Ins N W (n+d) e := by
  have wn := a.width
  have tn := b.width
  have bn := b.size
  have r : Free W (n+d) e := by
    intro k i j u v s z
    rw [show i = push m d (i-d) by rw [push_right (by omega : m ≤ i-d)]; omega,
        show j = push m d (j-d) by rw [push_right (by omega : m ≤ j-d)]; omega] at z
    obtain ⟨g,j',_,eq,c⟩ := a.old z
    obtain rfl := (pushMono m d).injective eq
    exact b.free (by omega) (by omega) (by omega) c
  obtain ⟨N,h⟩ := r.omit (by omega)
  have s := h.width
  refine ⟨N,⟨by omega,by omega,?_,?_⟩,h⟩
  · have sq (j : Nat) : push (n+d) e (push m d j) = push m d (push n e j) := by
      unfold push; repeat' split
      all_goals omega
    intro k i j _
    have fs : push (n+d) e ∘ push m d = push m d ∘ push n e := funext sq
    rw [← h.rel,sq,sq,Addr.map_map,fs,← Addr.map_map,a.rel,b.rel]
  · intro k i j u v t z
    have w := h.rel.mpr z
    rw [push_left (d:=e) (by omega : i < n+d)] at w
    exact a.free u v (by unfold push; split <;> omega) w

theorem slide_rebase (s : Slide A W y d A.n) (w : W.n = A.n+d) (l : y < m)
    (a : m ≤ A.n) : Rebase A W (push y d) m := by
  refine ⟨a,w.trans (push_right (by omega : y ≤ A.n)).symm,
    (linear_shift y d).sub (Nat.le_of_lt l),s,?_⟩
  intro j b
  exact (Single.push (l.trans_le b) d).clear

theorem Virtual.rebase {p : Peak S x P y} (v : Virtual p V) (s : S.n = x+1)
    (a : y < m) (b : m ≤ x) : Rebase S V (push y (x-y)) m :=
  slide_rebase (by rw [s]; exact v.packed) (by rw [v.width,s]; omega) a (by omega)

theorem Ins.join (c : Ins T Z m d) (b : Rebase A T f m) (u : m ≤ f m) :
    Rebase A Z ((push m d) ∘ f) m :=
  b.comp (c.rebase.later u b.before)

theorem Ins.align (c : Ins T Z m d) (b : Rebase A T (push y e) m)
    (l : y < m) :
    Rebase A Z ((push m d) ∘ (push y e)) m :=
  c.join b (by rw [push_right (Nat.le_of_lt l)]; omega)

def twice (y L m d : Nat) : ℕ → ℕ := (push m d) ∘ (push y L)
theorem twice_cut (l : y < m) : twice y L m d m = m+L+d := by
  change push m d (push y L m) = _
  rw [push_right (Nat.le_of_lt l),push_right (by omega : m ≤ m+L)]

/-- W carries two copies of the left private segment, U two of the right one.
H uses left then right. For the second position all three base tables
are rebased by the same map f. For the first position we have a common
suffix T containing the right private copy. -/
theorem mix (a : Ins S A m d) (b : Ins S B m e) (w : S.n = x+1) (l : m ≤ x)
    (p : Peak S x P y) (before : y < m)
    (aw : Virtual (a.peak l p) W) (bu : Virtual (b.peak l p) U) :
    ∃ H T N, Ins T H m d ∧ Ins T U m e ∧ Same T p.down (x+1) ∧
      Same H A (m+d) ∧ Same U B (m+e) ∧
      Ins N W (twice y (x-y) m d m) d ∧ Ins N H (twice y (x-y) m d m) e ∧
      Rebase S N (twice y (x-y) m d) m ∧ Rebase A W (twice y (x-y) m d) m ∧
      Rebase B H (twice y (x-y) m d) m ∧
      (∃ V, Virtual p V ∧ Ins V N m d ∧ Same N A (m+d)) ∧
      Slide B T y (x-y) (x+e+1) ∧ T.n = x+e+(x-y)+1 := by
  obtain ⟨V,Z,v,zw,vz,az⟩ := a.outside_virtual l p aw before
  obtain ⟨V',T,v',tu,vt,bt⟩ := b.outside_virtual l p bu before
  have ve : V = V' := by
    have eq : y+(x-y) = x := Nat.add_sub_of_le (Nat.le_of_lt p.left)
    exact (slide_same v.packed v'.packed p.left.le
      (by rw [eq]; exact v.start.trans v'.start.symm)).eq v.width v'.width
  subst V'
  have sa : Same W A (m+d) :=
    (aw.start.restrict (by omega)).trans ((a.peak l p).down_same.restrict (by omega))
  have sb : Same U B (m+e) :=
    (bu.start.restrict (by omega)).trans ((b.peak l p).down_same.restrict (by omega))
  have ts : Same T p.down (x+1) :=
    (vt.same.restrict (by omega)).trans v.start
  have at' : Same A T m :=
    a.same.trans ((p.down_same.symm.restrict l).trans (ts.symm.restrict (by omega)))
  obtain ⟨H,th,ha⟩ := Ins.build at' (d:=d) (by rw [a.width]; omega) tu.size
  obtain ⟨N,vn,nw⟩ := zw.flip vz (by omega)
  obtain ⟨N',vn',nh⟩ := th.flip vt (by omega)
  have nn : N = N' := vn.unique vn' <|
    (nw.same.symm.restrict (by omega)).trans ((sa.trans ha.symm).trans
      (nh.same.restrict (by omega)))
  subst N'
  refine ⟨H,T,N,th,tu,ts,ha,sb,?_,?_,vn.align (v.rebase w before l) before,?_,?_,⟨V,v,vn,(nw.same.symm.restrict (by omega)).trans sa⟩,bt,by rw [vt.width,v.width]; omega⟩
  · rw [twice_cut before]; exact nw
  · rw [twice_cut before]; exact nh
  · have aw' : A.n = x+d+1 := by rw [a.width,w]; omega
    exact zw.align (slide_rebase (by rw [aw']; exact az)
      (by have := vz.width; rw [v.width] at this; omega) before (by omega)) before
  · have bw' : B.n = x+e+1 := by rw [b.width,w]; omega
    exact th.align (slide_rebase (by rw [bw']; exact bt)
      (by have := vt.width; rw [v.width] at this; omega) before (by omega)) before

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.mix
