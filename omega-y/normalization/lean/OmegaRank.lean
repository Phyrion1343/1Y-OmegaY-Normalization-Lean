import OneYTruth.OmegaPTO
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Weak-magma ω-Y normalization for arbitrary legal inputs

The rank is the well-founded rank of the actual numerical expansion.
The order-type comparison of OmegaY.PTO only used a selected first child
of a seed. We give an initial labeling for *any* finite mountain and
carry out the descent with no generatedness assumption on the input.
-/
namespace OmegaY.Normalization
open Expansion Expansion.Dynamics Canonical Geometry Geometry.Frame PTO Ordinal
set_option autoImplicit false
set_option maxHeartbeats 1800000

scoped instance stepWF : IsWellFounded Expr Step := ⟨omegaY_step_wellFounded⟩

noncomputable def rank : Expr → Ordinal.{0} := IsWellFounded.rank Step

theorem rank_eq (s : Expr) :
    rank s = ⨆ t : {t // Step t s}, Order.succ (rank t.val) :=
  IsWellFounded.rank_eq Step s

variable {s t : Expr}

theorem step_lt (h : Step t s) : rank t < rank s := IsWellFounded.rank_lt_of_rel h

theorem desc_lt (h : Desc t s) : rank t < rank s := by
  induction h with
  | single h => exact step_lt h
  | tail _ h ih => exact ih.trans (step_lt h)

theorem le_of_steps {o : Ordinal.{0}} (l : ∀ t, Step t s → rank t < o) : rank s ≤ o := by
  apply not_lt.mp
  rw [rank_eq, Ordinal.lt_iSup_iff]
  rintro ⟨⟨t,h⟩,a⟩
  exact (l t h).not_ge (Order.lt_succ_iff.mp a)

theorem rank_interval (s : Expr) (o : Ordinal.{0}) (h : o ≤ rank s) :
    ∃ t, Dynamics.Path s t ∧ rank t = o := by
  induction s using omegaY_step_wellFounded.induction with
  | h s ih =>
    rcases h.eq_or_lt with e|l
    · exact ⟨s,.refl _,e.symm⟩
    rw [rank_eq,Ordinal.lt_iSup_iff] at l
    obtain ⟨⟨t,d⟩,a⟩ := l
    obtain ⟨v,p,r⟩ := ih t d (Order.lt_succ_iff.mp a)
    exact ⟨v,(Dynamics.Path.of_step d).trans p,r⟩

theorem generated_rank (s : GeneratedExpr) : rank s.val = rho s := by
  suffices aux : ∀ w : Expr, ∀ g : Generated w, rank w = rho ⟨w,g⟩ from aux s.val s.property
  intro w
  induction w using omegaY_step_wellFounded.induction with
  | h w ih =>
    intro g
    let a : GeneratedExpr := ⟨w,g⟩
    apply le_antisymm
    · apply le_of_steps
      rintro _ ⟨ne,n,rfl⟩
      rw [ih _ ⟨ne,n,rfl⟩ (g.next n)]
      exact child_lt a ne n
    by_cases ne : w.val = []
    · rw [rho_empty (s:=a) ne]
      exact zero_le
    apply (first_cofinal a ne).2
    rintro _ ⟨n,rfl⟩
    have l : Step (Dynamics.next w n) w := ⟨ne,n,rfl⟩
    change Order.succ (rho ⟨Dynamics.next w n,_⟩) ≤ rank w
    rw [← ih _ l (g.next n)]
    exact Order.succ_le_iff.mpr (step_lt l)

section Bound
variable {K r : Nat} {X : Type} [LinearOrder X] [WellFoundedLT X]
  (W : Bands K r X)

theorem reading_bound (s : Expr) (dim : KeyDimension s K) {f : Nat → X}
    (reads : Static.Reads W (diagram_normal s).toOrdered f) :
    rank s ≤ Order.succ (typein ((· < ·) : X → X → Prop) (f ((diagram s).size-1))) := by
  induction s using omegaY_step_wellFounded.induction generalizing f with
  | h s ih =>
    apply le_of_steps
    rintro _ ⟨ne,n,rfl⟩
    let t := Dynamics.next s n
    by_cases pos : t.val = []
    · apply Order.lt_succ_iff.mpr
      apply le_of_steps
      exact fun _ d => (d.1 pos).elim
    have run := next_diagram_run s n
    have width : 0 < (diagram t).size := by
      rw [build_size (diagram_build t)]
      exact List.length_pos_iff.mpr pos
    obtain ⟨g,a,b⟩ := Static.decrease (diagram_build s) ne dim run reads
      (diagram_normal t).toOrdered
    have l : Step t s := ⟨ne,n,rfl⟩
    exact Order.lt_succ_iff.mpr ((ih t l (l.key_dimension dim) a).trans
      (Order.succ_le_iff.mpr ((typein_lt_typein _).mpr (b _ (Nat.sub_lt width Nat.one_pos)))))

/-- At a fixed dimension one extra band above the maximal coefficient
suffices, plus the sentinel band of the clique construction. -/
theorem finite_bound (s : Expr) (dim : KeyDimension s K)
    (hc : ∀ u : (Frame.ofMountain (diagram s)).Node,
      Row.coeff ((Frame.ofMountain (diagram s)).height u) K ≤ r)
    (B : Bands K (r+2) X) : rank s < typeLT X := by
  let M := diagram s
  let F := Frame.ofMountain M
  let h := (diagram_normal s).toOrdered
  obtain ⟨a,m,low,full⟩ := B.clique F.width
  let f : Nat → X := fun j => if hj : j < F.width then a ⟨j,hj⟩ else B.p
  have fa (i : Fin F.width) : f i.val = a i := dif_pos i.isLt
  have inc : Static.Inc F.width f := by
    intro i j ij jn
    rw [show f i = _ from fa ⟨i,ij.trans jn⟩,show f j = _ from fa ⟨j,jn⟩]
    exact m ij
  have read : Static.Reads B h f := by
    refine ⟨inc,?_⟩
    intro e
    have le : band K e < r+1 := Nat.lt_succ_of_le (hc e.lower)
    have rel := full e.parent.1 e.lower.1 (rawParent_column_lt h e.parent_eq) _ le
    rw [← fa,← fa] at rel
    exact B.weaken rel (Static.fits _ inc) (le_high _)
  have last : f (M.size-1) < B.E := by
    dsimp only [f]
    split
    · exact low _
    · exact B.lt
  exact ((reading_bound B s dim read).trans (Order.succ_le_iff.mpr
    ((typein_lt_typein _).mpr last))).trans_lt (typein_lt_type _ _)

end Bound

/-- Every legal input whose mountain is supported in degrees through K
has rank strictly below the actual seed [1,K+3]. -/
theorem below_seed {K : Nat} (s : Expr) (dim : KeyDimension s K) :
    rank s < b (K+1) := by
  let F := Frame.ofMountain (diagram s)
  let r := Finset.univ.sup (fun u : F.Node => Row.coeff (F.height u) K)
  have hc (u : F.Node) : Row.coeff (F.height u) K ≤ r :=
    Finset.le_sup (f:=fun v : F.Node => Row.coeff (F.height v) K) (Finset.mem_univ u)
  obtain ⟨X,o,w,_,⟨B⟩,e⟩ := (minimum K (r+2)).1
  have h := finite_bound s dim hc B
  rw [e] at h
  rw [← Final.scale_eq seven K]
  exact h.trans_le ((scale_lub K).1 ⟨r+1,rfl⟩)

theorem below_type (s : Expr) : rank s < omegaType := by
  obtain ⟨K,d⟩ := key_dimension_exists s
  exact (below_seed s d).trans (rho_lt (PTO.root (K+1)))

theorem exists_unique (s : Expr) :
    ∃! t : Expr, Generated t ∧ rank t = rank s := by
  obtain ⟨u,hu⟩ := typein_surj Before (below_type s)
  change rho u = rank s at hu
  refine ⟨u.val,⟨u.property,(generated_rank u).trans hu⟩,?_⟩
  rintro t ⟨gt,rt⟩
  have e : rho (⟨t,gt⟩ : GeneratedExpr) = rho u :=
    (generated_rank _).symm.trans (rt.trans hu.symm)
  exact congrArg Subtype.val ((typein_inj Before).mp e)

end OmegaY.Normalization

#print axioms OmegaY.Normalization.below_seed
#print axioms OmegaY.Normalization.exists_unique
