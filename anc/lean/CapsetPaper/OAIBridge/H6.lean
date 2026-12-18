import CapsetPaper.OAIBridge.B2
import CapsetPaper.OAIBridge.Geodesic

/-!
# (H6) Curvature from OpenAI's `SpectralPlacementPrices.catZero`

Paper II's (H6) `H_cat K`: every complete geodesic metric space carrying Paper II spectral-space
prices is CAT(0) (`Geom.IsCAT0`).  It is implied by OpenAI's `SpectralPlacementPrices.catZero`
together with OpenAI's spectral-point theorems `rawLogPrice_transport` and
`rawWireDistance_le_group_diagonal` (all three restated in `Defs.lean`), through bridge B2
(`B2.lean`) and bridge G (`Geodesic.lean`).  Completeness is not used.
-/

namespace CapsetPaper.OAIBridge

universe u

variable {K : Type u} [Field K]

/-- **(H6) from OpenAI's theorems.** -/
theorem H_cat_of_OAI (hcat : OAI_catZero K) (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K) : H_cat K := by
  intro Y _ hP _ hgeo
  obtain ⟨P⟩ := hP
  exact isCAT0_of_oaiCATZero
    (hcat Y (toOAISpp P hTr hDi) (oaiIsGeodesic_of_isGeodesicSpace hgeo))

end CapsetPaper.OAIBridge
