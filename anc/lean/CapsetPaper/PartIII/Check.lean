module

public import CapsetPaper.PartIII.Proofs

/-! # Part III: axiom check of the proved statements (standard axioms only)

Each line must report only `propext`, `Classical.choice`, `Quot.sound`. -/

open CapsetPaper.Shannon

-- Main Theorem D and Section 9.1
#print axioms mainThm_D
#print axioms thm_9_1
#print axioms thm_9_2_lower
#print axioms cor_9_4_if
-- Section 9.2
#print axioms lemma_9_5
#print axioms lemma_9_6
#print axioms prop_9_7
-- Section 9.3
#print axioms remark_9_8
#print axioms fact_PRec
-- Section 9.5
#print axioms lemma_9_10
#print axioms goodBox_4_6
-- in-text facts
#print axioms fact_Cq_labeling
#print axioms fact_indep_iff_separated
#print axioms fact_F_profile
#print axioms fact_alpha_small_of_C7
#print axioms alpha3_le_q9
#print axioms fact_alpha_C7_cube
#print axioms fact_alpha_small
-- Theorem 9.2 from the computational hypothesis Search4D
#print axioms thm_9_2_q7
#print axioms thm_9_2_q9
#print axioms thm_9_2
#print axioms fact_fifth_power_upper
#print axioms step1_classify_q7
#print axioms step1_classify_q9
-- Theorem 9.3 and Corollary 9.4 from the computational hypothesis B45Unsat
#print axioms thm_9_3
#print axioms thm_9_3_equiv
#print axioms cor_9_4
#print axioms fact_orthant_iff_mu
#print axioms fact_orthant_iff_good
#print axioms not_good_4_5
#print axioms Goodbox.goodboxCnf_sat
-- remaining statement proofs
#print axioms fact_step1_q7
#print axioms fact_step1_q9
