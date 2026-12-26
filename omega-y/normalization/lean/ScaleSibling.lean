import ScaleAbsorb

/-!
Deletion of an earlier independent sibling. It suffices to verify its local domination once.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
/-- For each probe of the longer table, a *single* child of the shorter
one dominates the whole probe even after an arbitrary prefix change. -/
theorem Reserve.probes (s : Reserve S A m d) (a : Ins S A m d)
    (p : Peak S x K y) (w : S.n = x+1) (t : Touch p.down m x) (n : Nat) :
    ∃ D, Goes D S ∧ Uniform (A.probe n) D m := by
  induction n generalizing A S m x K y with
  | zero =>
    have l := Nat.le_of_lt t.lt
    have aw : A.n = x+d+1 := by rw [a.width,w]; omega
    obtain ⟨W,u,_⟩ := (a.peak l p).virtual_exists
    rw [probe,(Opened.copy aw _ u).eq.1]
    exact s.absorb a p w t (a.down l p) ((a.peak l p).down_same.restrict (by omega)) (.inr rfl)
  | succ n ih =>
    have l := Nat.le_of_lt t.lt
    have aw : A.n = x+d+1 := by rw [a.width,w]; omega
    obtain ⟨W,u,_⟩ := (a.peak l p).virtual_exists
    rw [probe,(Opened.copy aw _ u).eq.2]
    have wa : Same W A (m+d) :=
      (u.start.restrict (by omega)).trans ((a.peak l p).down_same.restrict (by omega))
    rcases Nat.lt_or_ge y m with b|b
    · obtain ⟨V,Z,v,h,i,r⟩ := a.outside_virtual l p u b
      let f := push y (x-y)
      have fm : f m = m+(x-y) := push_right (Nat.le_of_lt b)
      have fx : f x = x+(x-y) := push_right (Nat.le_of_lt p.left)
      have fy : f y = x := v.first
      have ax : Rebase A Z f m := by
        apply slide_rebase _ _ b (by omega)
        · rw [aw]; exact r
        · rw [i.width,v.width]; omega
      have im : Ins V Z (f m) d := by rw [fm]; exact i
      have st := v.rebase w b l
      have rv := s.change a st ax im.same (by omega)
      have e : Touch v.peak.down (f m) (f x) := t.map (st.injects.both_down p v.peak rfl)
      obtain ⟨C,c,q⟩ := ih rv im v.peak v.last e
      have mfx : f m ≤ f x := st.mono.monotone l
      have r₀ : m ≤ push (f m) d (f y) := by
        rw [fy,push_left (by omega : x < f m)]; exact l
      have zw : Z.n = f x+d+1 := by rw [im.width,v.width]; omega
      have zp := im.peak mfx v.peak
      obtain ⟨i',ww⟩ := h.probes zw zp r₀ n
      have mv : f m < V.n := st.inside (by omega)
      have zz := (zp.probes zw n).2
      have zt : Same (Z.probe n) C (f m) :=
        (zz.restrict (by omega)).trans ((zp.down_same.restrict (by omega)).trans
          (im.same.trans (c.start mv).2.symm))
      have cs : m ≤ C.n := by have := (c.start mv).1; omega
      change Uniform (Z.probe n) C (f m) at q
      have zc := q.smaller (by omega : m ≤ f m) (by have := (zp.probes zw n).1; omega)
        (c.start mv).1 zt
      have wc : Same W C m := ((h.same.trans (im.same.restrict (by omega))).trans ((c.start mv).2.symm.restrict (by omega)))
      obtain ⟨H,ci,hc⟩ := Ins.build wc (d:=d) (by rw [h.width]; have := h.size; omega) cs
      obtain ⟨D,ds,r'⟩ := s.absorb a p w t ci (hc.trans wa) (.inl (v.shift_step w c))
      exact ⟨D,ds,(zc.insert i' ci (ww.trans hc.symm)).trans r' (by rw [ci.width]; omega)
        ((hc.trans ww.symm).restrict (by omega))⟩
    · obtain ⟨V,v,h⟩ := a.inside_virtual l p u b
      obtain ⟨D,c,g⟩ := ih (s.advance a v w h wa l) h v.peak v.last (v.anchored t b)
      exact ⟨D,v.shift_step w c,g⟩

theorem Reserve.equal (s : Reserve S A m d) (a : Ins S A m d)
    (p : Peak S x K y) (w : S.n = x+1) (t : Touch p.down m x) : A.rho = S.rho := by
  refine le_antisymm (le_of_probes ?_) a.rho
  intro n
  obtain ⟨D,c,u⟩ := s.probes a p w t n
  have l := Nat.le_of_lt t.lt
  have aw : A.n = x+d+1 := by rw [a.width,w]; omega
  obtain ⟨r,h⟩ := (a.peak l p).probes aw n
  obtain ⟨dn,g⟩ := c.start (by omega : m < S.n)
  have ss : Same (A.probe n) D m := (h.restrict (by omega)).trans
    (((a.peak l p).down_same.restrict (by omega)).trans (a.same.trans g.symm))
  exact lt_of_le_of_lt (u.apply (by omega) dn ss) (step_lt c)

theorem Reserve.uniform (s : Reserve S A m d) (a : Ins S A m d)
    (p : Peak S x K y) (w : S.n = x+1) (t : Touch p.down m x) : Uniform A S m := by
  intro X Y f b c h
  have l := Nat.le_of_lt t.lt
  have e := c.peak l p
  exact le_of_eq ((s.change a c b h (by omega)).equal (a.rebased c b h) e
    (c.end_eq l w) (t.map (c.injects.both_down p e rfl)))

/-- Exact boundary case. Even a new row below the active one can only
add bits to the virtual copy used for this upper bound. -/
theorem Ins.at_root (a : Ins S A m d) (p : Peak S (m+d) K m)
    (w : S.n = m+d+1) (h : Same A S (m+d)) : Uniform A S m := by
  intro X Y f b c s
  have j := a.rebased c b s
  have eq : f (m+d) = f m+d := add_on b.linear (Nat.le_refl _) d
  have pre := b.same_tail c s h (by omega)
  have e := c.peak (by omega : m ≤ m+d) p
  have wy := c.end_eq (by omega : m ≤ m+d) w
  rw [eq] at pre e wy
  obtain ⟨V,v,_⟩ := e.virtual_exists
  have t : Slide Y V (f m) d Y.n := by rw [wy]; simpa using v.packed
  have r : Same X V (f m+d) :=
    pre.trans ((v.start.restrict (Nat.le_succ _)).trans e.down_same).symm
  exact le_trans (j.cover r (by rw [v.width,wy]; omega) t).le (le_of_eq (v.equal wy))

theorem Reserve.of_desc (h : Desc (A.take (m+d)) S) : Reserve S A m d := by
  cases h with
  | single v => exact ⟨_,v,Uniform.refl _ _⟩
  | tail v r => exact ⟨_,r,Desc.uniform v m⟩

theorem Ins.guard (a : Ins S A m d) (l : m ≤ x) (w : x ≤ S.n)
    (h : Uniform (A.take (x+d)) (S.take x) m) : A.rho = S.rho := by
  refine le_antisymm ?_ a.rho
  apply context (r:=x-m) a (.id a.size) (by omega)
  rw [Nat.add_sub_of_le l,Nat.add_zero]
  exact h

/-- Independent sibling deletion before a later branch, with no restriction
on the remaining suffix except that it skips the deleted columns. -/
theorem sibling (a : Ins S A m d) (w : x < S.n) (p : Peak (S.take (x+1)) x K y)
    (h : (Desc (A.take (m+d)) (S.take (x+1)) ∧ Touch p.down m x) ∨
      (m = y ∧ m+d = x ∧ Same A S x)) : A.rho = S.rho := by
  have l : m < x := by
    rcases h with h|⟨rfl,_,_⟩
    · exact h.2.lt
    · exact p.left
  have v : (S.take (x+1)).n = x+1 := Nat.min_eq_left w
  have b := a.trim (by omega : m ≤ x+1) w
  apply a.guard (by omega) w
  rcases h with ⟨h,t⟩|⟨rfl,rfl,s⟩
  · exact Reserve.uniform (Reserve.of_desc (by rw [take_take _ (by omega)]; exact h)) b p v t
  · exact b.at_root p v (((take_same _ _).restrict (by omega)).trans
      (s.trans ((take_same _ _).symm.restrict (by omega))))

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Reserve.equal
#print axioms OmegaY.Normalization.Scale.Table.sibling
