import CapsetPaper
import CapsetPaper.PartI.Proof.All

open Lean Meta Elab Command

/-- `#audit_exact S t`: is `type(t)` alpha-equivalent to `∀ params, S params`? -/
elab "#audit_exact " s:ident t:ident : command => liftTermElabM do
  let env ← getEnv
  let sN := s.getId
  let tN := t.getId
  let some sci := env.find? sN | throwError "AUDIT NOSTMT {sN}"
  let some tci := env.find? tN | throwError "AUDIT NOTHM {tN}"
  let isThm := match tci with | .thmInfo _ => true | _ => false
  if sci.levelParams.length != tci.levelParams.length then
    logInfo m!"AUDIT LEVELS-DIFFER {sN} {sci.levelParams} {tN} {tci.levelParams}"
  let lvls := sci.levelParams.map Level.param
  let tty := tci.type.instantiateLevelParams tci.levelParams (lvls.take tci.levelParams.length)
  let expected ← forallTelescope sci.type fun xs _ => mkForallFVars xs (mkAppN (mkConst sN lvls) xs)
  let exact := tty == expected
  let dq ← withTransparency .all <| isDefEq tty expected
  let tag := if exact && isThm then "EXACT" else if dq then "DEFEQ-ONLY" else "MISMATCH"
  logInfo m!"AUDIT {tag} {sN} := {tN} (theorem? {isThm})"
  if !exact then
    logInfo m!"AUDIT   expected: {expected}\n   actual: {tty}"

#audit_exact CapsetPaper.Geom.Berestovskii CapsetPaper.Geom.berestovskii_proof
#audit_exact CapsetPaper.Geom.CAT0_BergNikolaev CapsetPaper.Geom.cat0_bergNikolaev
#audit_exact CapsetPaper.Geom.CAT0_Ptolemaic CapsetPaper.Geom.cat0_Ptolemaic
#audit_exact CapsetPaper.Geom.CAT0_angle_strict CapsetPaper.Geom.cat0_angle_strict
#audit_exact CapsetPaper.Geom.CAT0_book_row CapsetPaper.Geom.cat0_book_row
#audit_exact CapsetPaper.Geom.CAT0_directions_CAT1 CapsetPaper.Geom.directions_CAT1_proof
#audit_exact CapsetPaper.Geom.CAT0_first_variation CapsetPaper.Geom.cat0_first_variation
#audit_exact CapsetPaper.Geom.CAT0_iff_comparison CapsetPaper.Geom.CAT0_iff_comparison_proof
#audit_exact CapsetPaper.Geom.CAT0_projection CapsetPaper.Geom.cat0_projection_proof
#audit_exact CapsetPaper.Geom.CAT0_stewart CapsetPaper.Geom.cat0_stewart
#audit_exact CapsetPaper.Geom.CAT0_uniquelyGeodesic CapsetPaper.Geom.cat0_uniquelyGeodesic
#audit_exact CapsetPaper.Geom.CAT1_angle_comparison CapsetPaper.Geom.CAT1_angle_comparison_proof
#audit_exact CapsetPaper.Geom.CAT1_unique_geodesic CapsetPaper.Geom.CAT1_unique_geodesic_proof
#audit_exact CapsetPaper.Geom.RTree_CAT0 CapsetPaper.Geom.RTree_CAT0_proof
#audit_exact CapsetPaper.Geom.alexAngle_triangle CapsetPaper.Geom.alexAngle_triangle_proof
#audit_exact CapsetPaper.Geom.cone_antipodal CapsetPaper.Geom.cone_antipodal_proof
#audit_exact CapsetPaper.Geom.cone_exists CapsetPaper.Geom.cone_exists_proof
#audit_exact CapsetPaper.Geom.cone_sector CapsetPaper.Geom.cone_sector_proof
#audit_exact CapsetPaper.Geom.directions_completion_exists CapsetPaper.Geom.directions_completion_exists_proof
#audit_exact CapsetPaper.Geom.l2Prod_CAT0 CapsetPaper.Geom.l2Prod_CAT0_proof
#audit_exact CapsetPaper.Geom.ultralimit_complete_geodesic CapsetPaper.Geom.ultralimit_complete_geodesic_proof
#audit_exact CapsetPaper.Geom.ultralimit_exists CapsetPaper.Geom.ultralimit_exists_proof
#audit_exact CapsetPaper.MeanWidthThreePoints CapsetPaper.Geom.meanWidthThreePoints_proof
#audit_exact CapsetPaper.PartI.Cor3_3 CapsetPaper.PartI.cor3_3
#audit_exact CapsetPaper.PartI.Lemma2_1 CapsetPaper.PartI.lemma2_1
#audit_exact CapsetPaper.PartI.Lemma2_2 CapsetPaper.PartI.lemma2_2
#audit_exact CapsetPaper.PartI.Lemma2_3 CapsetPaper.PartI.lemma2_3
#audit_exact CapsetPaper.PartI.Lemma3_1 CapsetPaper.PartI.lemma3_1
#audit_exact CapsetPaper.PartI.Lemma3_4 CapsetPaper.PartI.Euclid.lemma_3_4
#audit_exact CapsetPaper.PartI.Lemma3_5 CapsetPaper.PartI.Euclid.lemma_3_5
#audit_exact CapsetPaper.PartI.Lemma4_1 CapsetPaper.PartI.Euclid.lemma_4_1
#audit_exact CapsetPaper.PartI.Lemma4_2 CapsetPaper.PartI.Euclid.lemma_4_2
#audit_exact CapsetPaper.PartI.Lemma5_1 CapsetPaper.PartI.Euclid.lemma_5_1
#audit_exact CapsetPaper.PartI.Lemma5_2 CapsetPaper.PartI.Euclid.lemma_5_2
#audit_exact CapsetPaper.PartI.Lemma5_3 CapsetPaper.PartI.Euclid.lemma_5_3
#audit_exact CapsetPaper.PartI.Lemma5_4 CapsetPaper.PartI.lemma5_4
#audit_exact CapsetPaper.PartI.Lemma6_1 CapsetPaper.PartI.Euclid.lemma_6_1
#audit_exact CapsetPaper.PartI.Lemma6_1_bridge CapsetPaper.PartI.Euclid.lemma_6_1_bridge
#audit_exact CapsetPaper.PartI.Lemma7_1 CapsetPaper.PartI.Euclid.lemma_7_1
#audit_exact CapsetPaper.PartI.Prop1_1 CapsetPaper.PartI.Euclid.prop_1_1
#audit_exact CapsetPaper.PartI.Prop3_2 CapsetPaper.PartI.prop3_2
#audit_exact CapsetPaper.PartI.Prop4_3 CapsetPaper.PartI.prop4_3
#audit_exact CapsetPaper.PartI.Prop4_5 CapsetPaper.PartI.prop4_5
#audit_exact CapsetPaper.PartI.Prop5_5 CapsetPaper.PartI.prop5_5
#audit_exact CapsetPaper.PartI.TheoremA CapsetPaper.PartI.theoremA
#audit_exact CapsetPaper.PartI.TheoremB CapsetPaper.PartI.theoremB
#audit_exact CapsetPaper.PartI.Thm4_6 CapsetPaper.PartI.thm4_6
#audit_exact CapsetPaper.PartII.Conj_10_3_evidence CapsetPaper.PartII.conj_10_3_evidence
#audit_exact CapsetPaper.PartII.Corollary_8_24_kappaP CapsetPaper.PartII.corollary_8_24_kappaP
#audit_exact CapsetPaper.PartII.Corollary_8_24_tau_iff CapsetPaper.PartII.corollary_8_24_tau_iff
#audit_exact CapsetPaper.PartII.Corollary_8_24_tau_lt CapsetPaper.PartII.corollary_8_24_tau_lt
#audit_exact CapsetPaper.PartII.Corollary_8_7 CapsetPaper.corollary_8_7
#audit_exact CapsetPaper.PartII.Lemma_8_13 CapsetPaper.PartII.lemma_8_13
#audit_exact CapsetPaper.PartII.Lemma_8_5 CapsetPaper.PartII.lemma_8_5
#audit_exact CapsetPaper.PartII.Lemma_8_9 CapsetPaper.PartII.lemma_8_9
#audit_exact CapsetPaper.PartII.Proposition_10_4 CapsetPaper.PartII.Maj.prop_10_4
#audit_exact CapsetPaper.PartII.Proposition_8_10_a CapsetPaper.prop_8_10_a
#audit_exact CapsetPaper.PartII.Proposition_8_10_b CapsetPaper.PartII.prop_8_10_b
#audit_exact CapsetPaper.PartII.Proposition_8_2 CapsetPaper.prop_8_2
#audit_exact CapsetPaper.PartII.Proposition_8_4 CapsetPaper.prop_8_4
#audit_exact CapsetPaper.PartII.Proposition_L CapsetPaper.PartII.proposition_L
#audit_exact CapsetPaper.PartII.TheoremC CapsetPaper.theoremC
#audit_exact CapsetPaper.PartII.Theorem_8_11_i CapsetPaper.PartII.theorem_8_11_i
#audit_exact CapsetPaper.PartII.Theorem_8_11_ii CapsetPaper.PartII.theorem_8_11_ii
#audit_exact CapsetPaper.PartII.Theorem_8_11_iii CapsetPaper.theorem_8_11_iii
#audit_exact CapsetPaper.PartII.Theorem_8_14 CapsetPaper.PartII.theorem_8_14
#audit_exact CapsetPaper.PartII.Theorem_8_23_chain CapsetPaper.PartII.theorem_8_23_chain
#audit_exact CapsetPaper.PartII.Theorem_8_23_equiv CapsetPaper.PartII.theorem_8_23_equiv
#audit_exact CapsetPaper.PartII.Theorem_8_23_gap CapsetPaper.PartII.theorem_8_23_gap
#audit_exact CapsetPaper.PartII.Theorem_8_6_i CapsetPaper.PartII.theorem_8_6_i
#audit_exact CapsetPaper.PartII.Theorem_8_6_ii CapsetPaper.theorem_8_6_ii
#audit_exact CapsetPaper.Shannon.Cor_9_4 CapsetPaper.Shannon.cor_9_4
#audit_exact CapsetPaper.Shannon.Cor_9_4_if CapsetPaper.Shannon.cor_9_4_if
#audit_exact CapsetPaper.Shannon.Fact_Cq_labeling CapsetPaper.Shannon.fact_Cq_labeling
#audit_exact CapsetPaper.Shannon.Fact_F_profile CapsetPaper.Shannon.fact_F_profile
#audit_exact CapsetPaper.Shannon.Fact_PRec CapsetPaper.Shannon.fact_PRec
#audit_exact CapsetPaper.Shannon.Fact_alpha_C7_cube CapsetPaper.Shannon.fact_alpha_C7_cube
#audit_exact CapsetPaper.Shannon.Fact_alpha_small CapsetPaper.Shannon.fact_alpha_small
#audit_exact CapsetPaper.Shannon.Fact_fifth_power_upper CapsetPaper.Shannon.fact_fifth_power_upper
#audit_exact CapsetPaper.Shannon.Fact_indep_iff_separated CapsetPaper.Shannon.fact_indep_iff_separated
#audit_exact CapsetPaper.Shannon.Fact_orthant_iff_good CapsetPaper.Shannon.fact_orthant_iff_good
#audit_exact CapsetPaper.Shannon.Fact_orthant_iff_mu CapsetPaper.Shannon.fact_orthant_iff_mu
#audit_exact CapsetPaper.Shannon.Fact_step1_q7 CapsetPaper.Shannon.fact_step1_q7
#audit_exact CapsetPaper.Shannon.Fact_step1_q9 CapsetPaper.Shannon.fact_step1_q9
#audit_exact CapsetPaper.Shannon.Lemma_9_10 CapsetPaper.Shannon.lemma_9_10
#audit_exact CapsetPaper.Shannon.Lemma_9_5 CapsetPaper.Shannon.lemma_9_5
#audit_exact CapsetPaper.Shannon.Lemma_9_6 CapsetPaper.Shannon.lemma_9_6
#audit_exact CapsetPaper.Shannon.MainThm_D CapsetPaper.Shannon.mainThm_D
#audit_exact CapsetPaper.Shannon.Prop_9_7 CapsetPaper.Shannon.prop_9_7
#audit_exact CapsetPaper.Shannon.Remark_9_8 CapsetPaper.Shannon.remark_9_8
#audit_exact CapsetPaper.Shannon.Thm_9_1 CapsetPaper.Shannon.thm_9_1
#audit_exact CapsetPaper.Shannon.Thm_9_2 CapsetPaper.Shannon.thm_9_2
#audit_exact CapsetPaper.Shannon.Thm_9_2_lower CapsetPaper.Shannon.thm_9_2_lower
#audit_exact CapsetPaper.Shannon.Thm_9_2_q7 CapsetPaper.Shannon.thm_9_2_q7
#audit_exact CapsetPaper.Shannon.Thm_9_2_q9 CapsetPaper.Shannon.thm_9_2_q9
#audit_exact CapsetPaper.Shannon.Thm_9_3 CapsetPaper.Shannon.thm_9_3
#audit_exact CapsetPaper.Shannon.Thm_9_3_equiv CapsetPaper.Shannon.thm_9_3_equiv
#audit_exact CapsetPaper.StrassenDuality CapsetPaper.strassenDuality
#audit_exact CapsetPaper.TauSpec CapsetPaper.tauSpec
#audit_exact CapsetPaper.Tensor.AsymptoticRankIsLimit CapsetPaper.Tensor.asymptoticRankIsLimit_exact

#print axioms CapsetPaper.Geom.berestovskii_proof
#print axioms CapsetPaper.Geom.cat0_bergNikolaev
#print axioms CapsetPaper.Geom.cat0_Ptolemaic
#print axioms CapsetPaper.Geom.cat0_angle_strict
#print axioms CapsetPaper.Geom.cat0_book_row
#print axioms CapsetPaper.Geom.directions_CAT1_proof
#print axioms CapsetPaper.Geom.cat0_first_variation
#print axioms CapsetPaper.Geom.CAT0_iff_comparison_proof
#print axioms CapsetPaper.Geom.cat0_projection_proof
#print axioms CapsetPaper.Geom.cat0_stewart
#print axioms CapsetPaper.Geom.cat0_uniquelyGeodesic
#print axioms CapsetPaper.Geom.CAT1_angle_comparison_proof
#print axioms CapsetPaper.Geom.CAT1_unique_geodesic_proof
#print axioms CapsetPaper.Geom.RTree_CAT0_proof
#print axioms CapsetPaper.Geom.alexAngle_triangle_proof
#print axioms CapsetPaper.Geom.cone_antipodal_proof
#print axioms CapsetPaper.Geom.cone_exists_proof
#print axioms CapsetPaper.Geom.cone_sector_proof
#print axioms CapsetPaper.Geom.directions_completion_exists_proof
#print axioms CapsetPaper.Geom.l2Prod_CAT0_proof
#print axioms CapsetPaper.Geom.ultralimit_complete_geodesic_proof
#print axioms CapsetPaper.Geom.ultralimit_exists_proof
#print axioms CapsetPaper.Geom.meanWidthThreePoints_proof
#print axioms CapsetPaper.PartI.cor3_3
#print axioms CapsetPaper.PartI.lemma2_1
#print axioms CapsetPaper.PartI.lemma2_2
#print axioms CapsetPaper.PartI.lemma2_3
#print axioms CapsetPaper.PartI.lemma3_1
#print axioms CapsetPaper.PartI.Euclid.lemma_3_4
#print axioms CapsetPaper.PartI.Euclid.lemma_3_5
#print axioms CapsetPaper.PartI.Euclid.lemma_4_1
#print axioms CapsetPaper.PartI.Euclid.lemma_4_2
#print axioms CapsetPaper.PartI.Euclid.lemma_5_1
#print axioms CapsetPaper.PartI.Euclid.lemma_5_2
#print axioms CapsetPaper.PartI.Euclid.lemma_5_3
#print axioms CapsetPaper.PartI.lemma5_4
#print axioms CapsetPaper.PartI.Euclid.lemma_6_1
#print axioms CapsetPaper.PartI.Euclid.lemma_6_1_bridge
#print axioms CapsetPaper.PartI.Euclid.lemma_7_1
#print axioms CapsetPaper.PartI.Euclid.prop_1_1
#print axioms CapsetPaper.PartI.prop3_2
#print axioms CapsetPaper.PartI.prop4_3
#print axioms CapsetPaper.PartI.prop4_5
#print axioms CapsetPaper.PartI.prop5_5
#print axioms CapsetPaper.PartI.theoremA
#print axioms CapsetPaper.PartI.theoremB
#print axioms CapsetPaper.PartI.thm4_6
#print axioms CapsetPaper.PartII.conj_10_3_evidence
#print axioms CapsetPaper.PartII.corollary_8_24_kappaP
#print axioms CapsetPaper.PartII.corollary_8_24_tau_iff
#print axioms CapsetPaper.PartII.corollary_8_24_tau_lt
#print axioms CapsetPaper.corollary_8_7
#print axioms CapsetPaper.PartII.lemma_8_13
#print axioms CapsetPaper.PartII.lemma_8_5
#print axioms CapsetPaper.PartII.lemma_8_9
#print axioms CapsetPaper.PartII.Maj.prop_10_4
#print axioms CapsetPaper.prop_8_10_a
#print axioms CapsetPaper.PartII.prop_8_10_b
#print axioms CapsetPaper.prop_8_2
#print axioms CapsetPaper.prop_8_4
#print axioms CapsetPaper.PartII.proposition_L
#print axioms CapsetPaper.theoremC
#print axioms CapsetPaper.PartII.theorem_8_11_i
#print axioms CapsetPaper.PartII.theorem_8_11_ii
#print axioms CapsetPaper.theorem_8_11_iii
#print axioms CapsetPaper.PartII.theorem_8_14
#print axioms CapsetPaper.PartII.theorem_8_23_chain
#print axioms CapsetPaper.PartII.theorem_8_23_equiv
#print axioms CapsetPaper.PartII.theorem_8_23_gap
#print axioms CapsetPaper.PartII.theorem_8_6_i
#print axioms CapsetPaper.theorem_8_6_ii
#print axioms CapsetPaper.Shannon.cor_9_4
#print axioms CapsetPaper.Shannon.cor_9_4_if
#print axioms CapsetPaper.Shannon.fact_Cq_labeling
#print axioms CapsetPaper.Shannon.fact_F_profile
#print axioms CapsetPaper.Shannon.fact_PRec
#print axioms CapsetPaper.Shannon.fact_alpha_C7_cube
#print axioms CapsetPaper.Shannon.fact_alpha_small
#print axioms CapsetPaper.Shannon.fact_fifth_power_upper
#print axioms CapsetPaper.Shannon.fact_indep_iff_separated
#print axioms CapsetPaper.Shannon.fact_orthant_iff_good
#print axioms CapsetPaper.Shannon.fact_orthant_iff_mu
#print axioms CapsetPaper.Shannon.fact_step1_q7
#print axioms CapsetPaper.Shannon.fact_step1_q9
#print axioms CapsetPaper.Shannon.lemma_9_10
#print axioms CapsetPaper.Shannon.lemma_9_5
#print axioms CapsetPaper.Shannon.lemma_9_6
#print axioms CapsetPaper.Shannon.mainThm_D
#print axioms CapsetPaper.Shannon.prop_9_7
#print axioms CapsetPaper.Shannon.remark_9_8
#print axioms CapsetPaper.Shannon.thm_9_1
#print axioms CapsetPaper.Shannon.thm_9_2
#print axioms CapsetPaper.Shannon.thm_9_2_lower
#print axioms CapsetPaper.Shannon.thm_9_2_q7
#print axioms CapsetPaper.Shannon.thm_9_2_q9
#print axioms CapsetPaper.Shannon.thm_9_3
#print axioms CapsetPaper.Shannon.thm_9_3_equiv
#print axioms CapsetPaper.strassenDuality
#print axioms CapsetPaper.tauSpec
#print axioms CapsetPaper.Tensor.asymptoticRankIsLimit_exact

