import CapsetPaper.OAIBridge.H579

open CapsetPaper CapsetPaper.OAIBridge

#print axioms CapsetPaper.OAIBridge.H5_H6_H7_H9_of_OAI
#print axioms CapsetPaper.OAIBridge.H_geod_of_OAI
#print axioms CapsetPaper.OAIBridge.H_geod_embed_of_OAI
#print axioms CapsetPaper.OAIBridge.H_geod_convex_of_OAI
#print axioms CapsetPaper.OAIBridge.H_cat_of_OAI
#print axioms CapsetPaper.OAIBridge.H_euclid_of_OAI
#print axioms CapsetPaper.OAIBridge.H_patch_of_OAI
#print axioms CapsetPaper.OAIBridge.toOAISpp
#print axioms CapsetPaper.OAIBridge.toSpectralSpace
#print axioms CapsetPaper.OAIBridge.price_unit_two_eq_diagonal
#print axioms CapsetPaper.OAIBridge.oaiCATZero_inner
#print axioms CapsetPaper.OAIBridge.oaiMeanWidth_eq_meanWidth
#print axioms CapsetPaper.OAIBridge.toOAIPoint
#print axioms CapsetPaper.OAIBridge.OAISpectralPoint.toSpectralPoint
#print axioms CapsetPaper.OAIBridge.rawAdd_restrEq_dsum
#print axioms CapsetPaper.OAIBridge.spectralPointEquiv

/-- The statement proved, with Paper II's four hypotheses spelled out by name. -/
example (K : Type) [Field K]
    (h1 : OAI_rawLogPrice_transport K) (h2 : OAI_rawWireDistance_le_group_diagonal K)
    (h3 : OAI_catZero K) (h4 : OAI_exists_complete_catZero_extension K)
    (h5 : OAI_joint_convexity K) (h6 : OAI_matrix_spectral_plane K)
    (h7 : OAI_flatDiagonalLaw_chart K) (h8 : OAI_binaryDiagonal_fraction K) :
    (H_geod_embed K ∧ H_geod_convex K) ∧ H_cat K ∧ H_euclid K ∧ H_patch K :=
  H5_H6_H7_H9_of_OAI h1 h2 h3 h4 h5 h6 h7 h8
