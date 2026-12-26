import cli.Main
import cli.Lift
import cli.Certificate
import Examples
import TailForm
import DescendantType

/-! # Review entry point

This imports the normalizer, the independent examples, and the record
checker. Run `lake env leanchecker --fresh cli.Audit` for a fresh replay.
-/
open OneY.Normalization

#check normalization
#check normalization_order_type
#check Machine.normalizeLarge_equal
#check Machine.normalizeLarge_lt
#check normalization_interval
#check standard_iff_maximal
#check standard_iff_greatest
#check standard_iff_reachable_from_above
#check reaches_standard_iff
#check normalization_upper
#check expand_concat
#check rank_concat
#check normalization_concat
#check normalization_withOnes
#check has_ones_iff
#check proper_order_type
#check rank_eq_iff_proper_iso
#check normalization_iff_proper_iso
#check normalize_iff_proper_embedding
#check normalizeProperIso
#check standard_iff_greatest_of_type
#check Y1Check.report_correct
#check Route.verify_sound
#check Route.certified_by_pair
#check Route.short_path_iff
#check Route.normalization_witness
#check Y1Check.Claim.sound
#check Y1Check.record_sound
#check Y1Check.Certificate.check_iff
#check Y1Check.Certificate.sound
#check LiftExample.strict_comparison

#print axioms Table.core_terminates
#print axioms Table.core_normalizes
#print axioms Machine.shortcut_independent
#print axioms Machine.normalizeLarge_eq
#print axioms normalization
#print axioms normalization_order_type
#print axioms normalization_fixed
#print axioms normalization_idempotent
#print axioms normalization_step
#print axioms normalization_interval
#print axioms Machine.normalizeLarge_equal
#print axioms Machine.normalizeLarge_lt
#print axioms Examples.normalize125
#print axioms Examples.normalize1358
#print axioms Machine.snapshot_eq
#print axioms Machine.expandPrefix_eq
#print axioms Machine.expandFast_eq
#print axioms Route.verify_sound
#print axioms Route.certified_by_pair
#print axioms Y1Check.report_eq
#print axioms Y1Check.report_correct
#print axioms Y1Check.matchesValues_iff

#print axioms Route.copiesFor_spec
#print axioms Route.witness_iff
#print axioms Route.short_path_iff
#print axioms Route.normalization_witness
#print axioms Y1Check.report_history
#print axioms Y1Check.log_rank
#print axioms Y1Check.saved_rank
#print axioms Y1Check.Claim.sound
#print axioms Y1Check.record_sound

#print axioms Y1Check.Certificate.check_iff
#print axioms Y1Check.Certificate.sound
#print axioms Y1Check.Certificate.complete
#print axioms LiftExample.normalize1257
#print axioms LiftExample.lifted_example
#print axioms LiftExample.inherited133
#print axioms LiftExample.compare1342565
#print axioms LiftExample.strict_comparison
#print axioms LiftExample.higher_lift

#print axioms normalization_greatest
#print axioms standard_iff_maximal
#print axioms reaches_standard_iff
#print axioms standard_lt_rank
#print axioms normalization_upper
#print axioms standard_iff_greatest
#print axioms standard_iff_reachable_from_above
#print axioms expand_concat
#print axioms rank_concat
#print axioms normalization_congr
#print axioms normalization_concat
#print axioms normalization_cancel_left
#print axioms normalization_compare_right
#print axioms rank_zero_iff
#print axioms rank_succ_iff
#print axioms rank_limit_iff
#print axioms Bad.strict_mono
#print axioms standard_appendOne_iff
#print axioms normalization_withOnes
#print axioms has_ones_iff

#print axioms proper_order_type
#print axioms proper_position
#print axioms rank_eq_iff_proper_iso
#print axioms normalization_iff_proper_iso
#print axioms normalize_iff_proper_embedding
#print axioms mapProper_bijective
#print axioms normalizeProperIso
#print axioms standard_iff_greatest_of_type
