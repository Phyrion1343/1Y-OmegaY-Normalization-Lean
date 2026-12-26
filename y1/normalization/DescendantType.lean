import FromAbove

/-! # The order type of the proper descendants of any legal input

The root need not be generated. Distinct paths ending at the same word
give just one element. The order compares the original numerical words.
-/
namespace OneY.Normalization
open Numeric
open ZeroY (Expr ExprLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Proper (s : Expr) := {t : Expr // ExpansionPath s t ∧ t ≠ s}
def properLt (s : Expr) (x y : Proper s) := ExprLt x.val y.val

theorem proper_increases {s : Expr} (a b : Proper s) (e : properLt s a b) :
    rank a.val < rank b.val :=
  descent_lt ((descendants_exprLt_iff wf a.property.1 b.property.1).mp e)

theorem proper_bound {s : Expr} (x : Proper s) : rank x.val < rank s :=
  rank_strict_of_path x.property.1 x.property.2

theorem proper_fills (s : Expr) {o : Ordinal.{0}} (lt : o < rank s) :
    ∃ t : Proper s, rank t.val = o := by
  obtain ⟨t,w,e⟩ := rank_interval s o lt.le
  exact ⟨⟨t,w,fun h => lt.ne (e.symm.trans (congrArg rank h))⟩,e⟩

instance properWellOrder (s : Expr) : IsWellOrder (Proper s) (properLt s) where
  wf := Subrelation.wf (fun {a b} h => proper_increases a b h)
    (InvImage.wf (fun x : Proper s => rank x.val) Ordinal.lt_wf)
  trichotomous a b u v := by
    rcases ZeroY.exprLt_trichotomy a.val b.val with e|h|h
    · exact Subtype.ext e
    · exact (u h).elim
    exact (v h).elim

noncomputable def properSegment (s : Expr) :
    @PrincipalSeg (Proper s) Ordinal.{0} (properLt s) (· < ·) := by
  refine ⟨RelEmbedding.ofMonotone (fun x : Proper s => rank x.val)
    (fun a b e => proper_increases a b e),rank s,fun o => ?_⟩
  change (∃ x : Proper s, rank x.val = o) ↔ o < rank s
  exact ⟨by rintro ⟨x,rfl⟩;exact proper_bound x,proper_fills s⟩

/-- Even for a nonstandard root, the lexicographic order on its
proper descendants has exactly the native one-step rank. -/
theorem proper_order_type (s : Expr) : Ordinal.type (properLt s) = rank s := by
  change (Ordinal.typein (properLt s)).top = (properSegment s).top
  rw [Subsingleton.elim (Ordinal.typein (properLt s)) (properSegment s)]

theorem proper_position {s : Expr} (t : Proper s) :
    Ordinal.typein (properLt s) t = rank t.val :=
  PrincipalSeg.eq _ (properSegment s) t

theorem rank_eq_iff_proper_iso (s t : Expr) :
    rank s = rank t ↔ Nonempty (properLt s ≃r properLt t) := by
  rw [← proper_order_type,← proper_order_type,Ordinal.type_eq]

theorem normalization_iff_proper_iso (s t : Expr) :
    normalizeLarge s = normalizeLarge t ↔ Nonempty (properLt s ≃r properLt t) :=
  (Machine.normalizeLarge_equal _ _).trans (rank_eq_iff_proper_iso _ _)

theorem normalize_iff_proper_embedding (s t : Expr) :
    ExprLt (normalizeLarge s) (normalizeLarge t) ↔
    Nonempty (PrincipalSeg (properLt s) (properLt t)) := by
  rw [Machine.normalizeLarge_lt,← proper_order_type,← proper_order_type,Ordinal.type_lt_iff]

theorem proper_cmp {s : Expr} (x y : Proper s) :
    properLt s x y ↔ rank x.val < rank y.val := by
  rw [← proper_position x,← proper_position y,Ordinal.typein_lt_typein]

def mapProper (s : Expr) (x : Proper s) : Proper (normalizeLarge s) :=
  let h := (Machine.normalizeLarge_lt _ _).mpr (proper_bound x)
  ⟨normalizeLarge x.val, (reaches_standard_iff (normalization x.val).1).mpr (ZeroY.SeqLt.asymm h),
    fun e => ZeroY.exprLt_irrefl _ (e ▸ h)⟩

theorem mapProper_bijective (s : Expr) : Function.Bijective (mapProper s) := by
  constructor
  · intro x y e
    have a : normalizeLarge x.val = normalizeLarge y.val := congrArg Subtype.val e
    have b := (Machine.normalizeLarge_equal _ _).mp a
    exact (Ordinal.typein_inj (properLt s)).mp (by rw [proper_position,proper_position,b])
  intro y
  have v : Generated y.val := path_generated (normalization s).1 y.property.1
  have l := proper_bound y
  rw [(normalization s).2.1] at l
  obtain ⟨x,e⟩ := proper_fills s l
  exact ⟨x,Subtype.ext ((Machine.normalizeLarge_iff _ _).mpr ⟨v,e.symm⟩)⟩

/-- The actual isomorphism can be chosen by normalizing each word.
No preservation of individual one-step expansion edges is required. -/
noncomputable def normalizeProperIso (s : Expr) :
    properLt s ≃r properLt (normalizeLarge s) where
  toEquiv := Equiv.ofBijective (mapProper s) (mapProper_bijective s)
  map_rel_iff' := by
    intro x y
    change ExprLt (normalizeLarge x.val) (normalizeLarge y.val) ↔ properLt s x y
    exact (Machine.normalizeLarge_lt _ _).trans (proper_cmp x y).symm

@[simp] theorem normalizeProperIso_apply (s : Expr) (x : Proper s) :
    (normalizeProperIso s x).val = normalizeLarge x.val := rfl

theorem standard_iff_greatest_of_type (s : Expr) :
    Generated s ↔ ∀ t : Expr, Nonempty (properLt t ≃r properLt s) → ¬ ExprLt s t := by
  simp only [standard_iff_maximal,← rank_eq_iff_proper_iso]

end OneY.Normalization
