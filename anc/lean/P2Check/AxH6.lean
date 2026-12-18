import CapsetPaper.OAIBridge.H6

open CapsetPaper CapsetPaper.OAIBridge

#print axioms CapsetPaper.OAIBridge.H_cat_of_OAI
#print axioms CapsetPaper.OAIBridge.toOAISpp
#print axioms CapsetPaper.OAIBridge.toOAISpp_price
#print axioms CapsetPaper.OAIBridge.rawDiagonal_two
#print axioms CapsetPaper.OAIBridge.isCAT0_of_oaiCATZero
#print axioms CapsetPaper.OAIBridge.isUniquelyGeodesic_of_oaiCATZero
#print axioms CapsetPaper.OAIBridge.isGeodesicSpace_of_oaiIsGeodesic
#print axioms CapsetPaper.OAIBridge.oaiIsGeodesic_of_isGeodesicSpace

/-- The statement proved, spelled out. -/
example (K : Type) [Field K] (h1 : OAI_catZero K) (h2 : OAI_rawLogPrice_transport K)
    (h3 : OAI_rawWireDistance_le_group_diagonal K) :
    ∀ (Y : Type) [MetricSpace Y], Nonempty (SpectralSpace K Y) → CompleteSpace Y →
      Geom.IsGeodesicSpace Y → Geom.IsCAT0 Y :=
  H_cat_of_OAI h1 h2 h3
