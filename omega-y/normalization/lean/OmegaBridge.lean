import OmegaReach
import DescendantType

/-!
# The exact 1-Y interval of weak-magma ω-Y

This file defines the unique rank correspondence. It proves the
cutoff and both round trips without assuming that an arbitrary
nonstandard numerical word is already in the common presentation.
-/
namespace OmegaY.Normalization.Bridge
open Expansion Expansion.Dynamics PTO Ordinal
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Initial := Proper (seed 2)
abbrev Y := OneY.Numeric.GeneratedExpr
abbrev ltO := properLt (seed 2)
abbrev ltY := OneY.Numeric.GeneratedLt
noncomputable abbrev ry := OneY.Normalization.rank
noncomputable abbrev ny := OneY.Normalization.Machine.normalizeLarge

theorem root_rank : rank (seed 2) = b 2 := generated_rank (PTO.root 2)

theorem in_interval (x : Expr) :
    Desc x (seed 2) ↔ Generated x ∧ Dynamics.Lex x (seed 2) := by
  constructor
  · intro h
    have g : Generated x := ⟨2,Dynamics.Path.of_desc h⟩
    exact ⟨g,(before_iff ⟨x,g⟩ (PTO.root 2)).mpr h⟩
  exact fun h => (before_iff ⟨x,h.1⟩ (PTO.root 2)).mp h.2

theorem small (x : Initial) : KeyDimension x.val 1 := by
  rcases (Dynamics.Path.of_desc x.property).eq_or_first_step with e | ⟨z,⟨_,n,rfl⟩,q⟩
  · exact False.elim ((desc_lt x.property).ne (congrArg rank e))
  exact q.key_dimension (seed_support 1 n (next_diagram_run (seed 2) n)).1

theorem small_standard (x : Expr) (g : Generated x) :
    KeyDimension x 1 ↔ Dynamics.Lex x (seed 2) := by
  constructor
  · intro k
    have h := below_seed x k
    rw [generated_rank ⟨x,g⟩] at h
    exact (typein_lt_typein Before).mp (show rho ⟨x,g⟩ < rho (PTO.root 2) from h)
  exact fun l => small ⟨x,(in_interval x).mpr ⟨g,l⟩⟩

theorem order_type : type ltO = type ltY := by
  rw [proper_type,root_rank,rank_calibration.2]

theorem y_pos (s : Y) : typein ltY s = ry s.val := by
  rw [← IsWellFounded.rank_eq_typein]
  exact OneY.Normalization.generated_order_rank s

theorem y_bound (s : ZeroY.Expr) : ry s < rank (seed 2) := by
  rw [root_rank,rank_calibration.2]
  let y : Y := ⟨ny s,(OneY.Normalization.normalization s).1⟩
  exact (show ry s = typein ltY y from
    ((y_pos y).trans (OneY.Normalization.normalization s).2.1).symm).trans_lt
      (typein_lt_type ltY y)

theorem exists_omega (s : ZeroY.Expr) : ∃! x : Initial, rank x.val = ry s := by
  obtain ⟨x,e⟩ := proper_fills _ (y_bound s)
  refine ⟨x,e,fun t h => ?_⟩
  rcases lex_trichotomy t.val x.val with a|a|a
  · exact False.elim ((proper_strict t x a).ne (h.trans e.symm))
  · exact Subtype.ext a
  exact False.elim ((proper_strict x t a).ne (e.trans h.symm))

theorem exists_y (s : Expr) (bnd : rank s < rank (seed 2)) : ∃! y : Y, ry y.val = rank s := by
  rw [root_rank,rank_calibration.2] at bnd
  obtain ⟨x,e⟩ := typein_surj ltY bnd
  refine ⟨x,(y_pos x).symm.trans e,fun t h => ?_⟩
  exact (typein_inj ltY).mp ((y_pos t).trans (h.trans e.symm))

noncomputable def toOmega (s : ZeroY.Expr) : Initial := (exists_omega s).choose
noncomputable def toOne (x : Initial) : Y :=
  (exists_y x.val (desc_lt x.property)).choose

theorem toOmega_spec (s : ZeroY.Expr) : rank (toOmega s).val = ry s :=
  (exists_omega s).choose_spec.1

theorem toOne_spec (x : Initial) : ry (toOne x).val = rank x.val :=
  (exists_y x.val (desc_lt x.property)).choose_spec.1

theorem toOmega_iff (s : ZeroY.Expr) (x : Initial) :
    toOmega s = x ↔ rank x.val = ry s := by
  refine ⟨fun h => h ▸ toOmega_spec s,fun h => ?_⟩
  exact ((exists_omega s).choose_spec.2 x h).symm

theorem toOne_iff (x : Initial) (s : Y) : toOne x = s ↔ ry s.val = rank x.val := by
  refine ⟨fun h => h ▸ toOne_spec x,fun h => ?_⟩
  exact ((exists_y x.val (desc_lt x.property)).choose_spec.2 s h).symm

@[simp] theorem round_omega (x : Initial) : toOmega (toOne x).val = x :=
  (toOmega_iff _ x).mpr (toOne_spec x).symm

@[simp] theorem round_one (s : Y) : toOne (toOmega s.val) = s :=
  (toOne_iff _ s).mpr (toOmega_spec s.val).symm

theorem round_arbitrary (s : ZeroY.Expr) : (toOne (toOmega s)).val = ny s :=
  (OneY.Normalization.normalization s).2.2 _ (toOne (toOmega s)).property
    ((toOne_spec _).trans (toOmega_spec s))

theorem exact_interval (s : Expr) :
    (∃ t : ZeroY.Expr, ry t = rank s) ↔ rank s < rank (seed 2) := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨t,e⟩
    exact e ▸ y_bound t
  obtain ⟨y,e,_⟩ := exists_y s h
  exact ⟨y.val,e⟩

theorem proper_iso (s : ZeroY.Expr) (x : Expr) :
    ry s = rank x ↔ Nonempty (OneY.Normalization.properLt s ≃r properLt x) := by
  unfold ry
  rw [← OneY.Normalization.proper_order_type,← proper_type,Ordinal.type_eq]

theorem monotone (s t : Y) :
    ltO (toOmega s.val) (toOmega t.val) ↔ ltY s t := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have q := proper_strict (toOmega s.val) (toOmega t.val) h
    rw [toOmega_spec,toOmega_spec] at q
    exact (OneY.Normalization.generated_rank_lt s.property t.property).mp q
  · have q := (OneY.Normalization.generated_rank_lt s.property t.property).mpr h
    change ry s.val < ry t.val at q
    rw [← toOmega_spec,← toOmega_spec] at q
    have g (v : Y) := ((in_interval _).mp (toOmega v.val).property).1
    have r := (lt_iff _ _).mpr q
    rw [(fixed _).mpr (g s),(fixed _).mpr (g t)] at r
    exact r

noncomputable def iso : ltY ≃r ltO where
  toFun s := toOmega s.val
  invFun := toOne
  left_inv := round_one
  right_inv := round_omega
  map_rel_iff' := monotone _ _

end OmegaY.Normalization.Bridge
#print axioms OmegaY.Normalization.Bridge.iso
#print axioms OmegaY.Normalization.Bridge.exact_interval
#print axioms OmegaY.Normalization.Bridge.round_arbitrary
#print axioms OmegaY.Normalization.Bridge.proper_iso
#print axioms OmegaY.Normalization.Bridge.small_standard
