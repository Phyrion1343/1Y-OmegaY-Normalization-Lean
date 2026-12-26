import ScaleFaceBack

/-!
Transport of a comparison after any admissible changes in the prefix. A whole repetition needs only the bound on the anchor group.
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
variable {p : Peak A x K y} {u₀ : Peak X (x+d) L z}
local notation "ν" => push (f a) d

theorem Pattern.face (h : Pattern p u₀ a)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d)
    (pair : PairRows B Y f a d K y L z) (hit : Touch X a (a+d)) :
    Face p u₀ B Y f a := by
  have ax := h.cut
  have x' : a+1 ≤ x+d := by omega
  have j : Slide A X a d x := by
    apply ((h.lowered.restrict (Nat.le_succ _)).source p.down_same.symm).target u₀.down_same
    intro i t
    exact (h.lowered.strict t).trans_eq (push_right h.cut.le)
  exact ⟨h,l,b.packed.restrict h.left.ge,c.packed.restrict h.right.ge,
    b.peak ax p,c.peak x' u₀,pre,
    Rebase.transport_slide j b c l pre gap hit ax (by rw [h.left]; omega)
      (by rw [h.right]; omega) h.pre,pair⟩

theorem moved_pattern (p : Peak B x K y) (u : Peak Y m L z) (e : m = x+d)
    (left : B.n = x+1) (right : Y.n = m+1) (cut : a < x) (pre : Same Y B (a+1))
    (lowered : Slide p.down u.down a d (x+1))
    (pos : z = μ y ∨ (y = a ∧ z = a)) (join : y = a → z = a → u.down L a (a+d))
    (ctrl : Controlled B Y a d) (hit : Touch Y a (a+d)) :
    Y.rho = B.rho := by
  subst m
  exact Pattern.equal (p:=p) (u:=u) ⟨left,right,cut,pre,lowered,pos,join⟩ ctrl hit

theorem Pattern.equal_after (h : Pattern p u₀ a) (ctrl : Controlled A X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d)
    (pair : PairRows B Y f a d K y L z) (hit : Touch X a (a+d)) : Y.rho = B.rho := by
  have v := h.face b c l pre gap pair hit
  have ax := h.cut
  have ap : a+1 ≤ x+d := by omega
  apply moved_pattern v.first v.last (l.add ax.le d) (b.end_eq ax h.left)
    (c.end_eq ap h.right) (b.mono ax) pre v.result _ _ (ctrl.change b c l)
  · rw [← l.add le_rfl]
    exact hit.map c.injects
  · rcases h.pos with t|⟨t,w⟩
    · exact .inl ((congrArg f t).trans (commute_up l b.mono _ _))
    · exact .inr ⟨congrArg f t,congrArg f w⟩
  intro y' z'
  have z₀ := h.join (b.mono.injective y') (b.mono.injective z')
  rw [← l.add le_rfl]
  exact (c.injects.both_down u₀ v.last rfl).apply z₀

theorem Repeated.stable (u : Repeated A X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d) (hit : Touch X a (a+d))
    (orig : Same X A (a+1)) : Y.rho = B.rho := by
  have u₁ := u
  obtain ⟨m,K,n,Z,p,left,wide,_,_,_,body⟩ := u₁
  have l' : a < A.n := p.left.trans p.bound
  have v := Rebase.transport_slide body b c l pre gap hit l' le_rfl wide.ge orig
  rw [← b.width] at v
  exact u.after b c l (by rw [l.succ le_rfl]; exact pre) v
    (by rw [c.width,b.width,wide,l.add l'.le])

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Pattern.equal_after
#print axioms OmegaY.Normalization.Scale.Table.Repeated.stable
