import OmegaRank

/-!
# Ordinal specification for ω-Y, including nonstandard input words

The chosen representative is a mathematical specification. Computations
and certificates have to establish equality to this specification.
-/
namespace OmegaY.Normalization
open Expansion Expansion.Dynamics PTO
set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable def normal (s : Expr) : Expr := Classical.choose (exists_unique s)

theorem spec (s : Expr) :
    Generated (normal s) ∧ rank (normal s) = rank s ∧
      ∀ t : Expr, Generated t → rank t = rank s → t = normal s := by
  have e := Classical.choose_spec (exists_unique s)
  exact ⟨e.1.1,e.1.2,fun t h g => e.2 t ⟨h,g⟩⟩

theorem normal_iff (s t : Expr) :
    normal s = t ↔ Generated t ∧ rank t = rank s := by
  constructor
  · rintro rfl
    exact ⟨(spec s).1,(spec s).2.1⟩
  exact fun h => ((spec s).2.2 t h.1 h.2).symm

theorem fixed (s : Expr) : normal s = s ↔ Generated s := by simp [normal_iff]

@[simp] theorem idempotent (s : Expr) : normal (normal s) = normal s :=
  (fixed _).mpr (spec s).1

theorem position (s : Expr) : rho ⟨normal s,(spec s).1⟩ = rank s :=
  (generated_rank _).symm.trans (spec s).2.1

theorem equal_iff (s t : Expr) : normal s = normal t ↔ rank s = rank t := by
  rw [normal_iff, (spec t).2.1]
  exact ⟨fun h => h.2.symm,fun h => ⟨(spec t).1,h.symm⟩⟩

theorem lt_iff (s t : Expr) : Dynamics.Lex (normal s) (normal t) ↔ rank s < rank t := by
  let a : GeneratedExpr := ⟨normal s,(spec s).1⟩
  let b : GeneratedExpr := ⟨normal t,(spec t).1⟩
  change Before a b ↔ rank s < rank t
  exact (before_iff a b).trans (((rho_lt_iff a b).symm).trans (by rw [← position s,← position t]))

theorem smaller_step {s t : Expr} (e : Step t s) : Dynamics.Lex (normal t) (normal s) :=
  (lt_iff t s).mpr (step_lt e)

abbrev Proper (s : Expr) := {t : Expr // Desc t s}
def properLt (s : Expr) (u v : Proper s) := Dynamics.Lex u.val v.val

theorem proper_strict {s : Expr} (u v : Proper s) (h : properLt s u v) : rank u.val < rank v.val :=
  desc_lt ((descendants_order_iff_of_wellFounded omegaY_step_wellFounded
    (.of_desc u.property) (.of_desc v.property)).mp h)

instance properWellOrder (s : Expr) : IsWellOrder (Proper s) (properLt s) where
  wf := Subrelation.wf (fun {u v} h => proper_strict u v h)
    (InvImage.wf (fun u : Proper s => rank u.val) Ordinal.lt_wf)
  trichotomous u v a b := by
    rcases lex_trichotomy u.val v.val with h|h|h
    · exact (a h).elim
    · exact Subtype.ext h
    · exact (b h).elim

theorem proper_fills (s : Expr) {o : Ordinal.{0}} (l : o < rank s) :
    ∃ u : Proper s, rank u.val = o := by
  obtain ⟨t,w,e⟩ := rank_interval s o l.le
  exact ⟨⟨t,w.eq_or_desc.resolve_left (fun h => l.ne (e.symm.trans (congrArg rank h)))⟩,e⟩

noncomputable def properSegment (s : Expr) :
    @PrincipalSeg (Proper s) Ordinal.{0} (properLt s) (· < ·) := by
  refine ⟨RelEmbedding.ofMonotone (fun u : Proper s => rank u.val)
    (fun _ _ h => proper_strict _ _ h),rank s,fun o => ?_⟩
  change (∃ u : Proper s, rank u.val = o) ↔ o < rank s
  exact ⟨by rintro ⟨u,rfl⟩; exact desc_lt u.property,proper_fills s⟩

theorem proper_type (s : Expr) : Ordinal.type (properLt s) = rank s := by
  change (Ordinal.typein (properLt s)).top = (properSegment s).top
  rw [Subsingleton.elim (Ordinal.typein (properLt s)) (properSegment s)]

theorem normal_iff_iso (s t : Expr) :
    normal s = normal t ↔ Nonempty (properLt s ≃r properLt t) := by
  rw [equal_iff,← proper_type,← proper_type,Ordinal.type_eq]

theorem standard_position {s : Expr} (g : Generated s) :
    rho ⟨s,g⟩ = rank s := (generated_rank _).symm

noncomputable def mapProper (s : Expr) (u : Proper s) : Proper (normal s) :=
  ⟨normal u.val, (generated_order_iff omegaY_step_wellFounded
    ⟨_,(spec u.val).1⟩ ⟨_,(spec s).1⟩).mp ((lt_iff _ _).mpr (desc_lt u.property))⟩

theorem proper_position {s : Expr} (u : Proper s) :
    Ordinal.typein (properLt s) u = rank u.val := PrincipalSeg.eq _ (properSegment s) u

theorem map_bijective (s : Expr) : Function.Bijective (mapProper s) := by
  constructor
  · intro u v e
    have h := (equal_iff u.val v.val).mp (congrArg Subtype.val e)
    exact (Ordinal.typein_inj (properLt s)).mp (by rw [proper_position,proper_position,h])
  intro v
  obtain ⟨k,g⟩ := (spec s).1
  have gv : Generated v.val := ⟨k,g.trans (.of_desc v.property)⟩
  have l := desc_lt v.property
  rw [(spec s).2.1] at l
  obtain ⟨u,e⟩ := proper_fills s l
  exact ⟨u,Subtype.ext ((normal_iff _ _).mpr ⟨gv,e.symm⟩)⟩

noncomputable def normalizeIso (s : Expr) : properLt s ≃r properLt (normal s) where
  toEquiv := Equiv.ofBijective (mapProper s) (map_bijective s)
  map_rel_iff' := by
    intro u v
    change Dynamics.Lex (normal u.val) (normal v.val) ↔ properLt s u v
    rw [lt_iff,← proper_position u,← proper_position v,Ordinal.typein_lt_typein]

end OmegaY.Normalization

#print axioms OmegaY.Normalization.spec
#print axioms OmegaY.Normalization.normal_iff_iso
#print axioms OmegaY.Normalization.normalizeIso
