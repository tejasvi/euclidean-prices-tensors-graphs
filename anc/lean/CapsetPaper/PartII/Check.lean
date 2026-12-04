module

public import CapsetPaper.PartII.Proofs

/-! # Part II and tensors: axiom check of the proved statements (standard axioms only)

Each line must report only `propext`, `Classical.choice`, `Quot.sound`. -/

open CapsetPaper CapsetPaper.PartII

-- auxiliary statements (Tensor/, Graph)
#print axioms Tensor.asymptoticRankIsLimit
#print axioms tauSpec
-- Section 8
#print axioms lemma_8_9
#print axioms lemma_8_13
#print axioms theorem_8_6_i_pseudometric
#print axioms tab_ptolemaic
#print axioms theorem_8_6_i_of_K1K3K2
#print axioms theorem_8_6_i
#print axioms CapsetPaper.theorem_8_6_ii
#print axioms CapsetPaper.corollary_8_7
#print axioms CapsetPaper.theoremC
#print axioms lemma_8_5
#print axioms CapsetPaper.prop_8_2
#print axioms CapsetPaper.prop_8_4
#print axioms prop_8_10_a_ineq
#print axioms prop_8_10_a_L
#print axioms prop_8_10_b
#print axioms CapsetPaper.prop_8_10_a
#print axioms theorem_8_11_i
#print axioms theorem_8_11_ii
#print axioms CapsetPaper.theorem_8_11_iii
#print axioms metricStar_CAT0
#print axioms metricStar_isRTree
#print axioms XStar_CAT0
#print axioms theorem_8_14
-- Section 10.2
#print axioms CapsetPaper.PartII.Maj.polygon_majorization
#print axioms CapsetPaper.PartII.Maj.prop_10_4
-- Paper II v2: evidence for Conjecture 10.3
#print axioms CapsetPaper.PartII.conj_10_3_evidence
#print axioms CapsetPaper.PartII.Lm_eq_of_n
