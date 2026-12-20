import CapsetPaper
import CapsetPaper.PartI.Proof.All
import CapsetPaper.V25.Tau
import CapsetPaper.PartI.QH.AsympAndM0
import CapsetPaper.PartI.QH.Balanced
import CapsetPaper.PartI.QH.BalancedGeo
import CapsetPaper.PartI.QH.Const
import CapsetPaper.PartI.QH.Cor77Corner
import CapsetPaper.PartI.QH.LiuAlt
import CapsetPaper.PartI.QH.MatStab
import CapsetPaper.PartI.QH.NoZhou
import CapsetPaper.PartI.QH.QuadHeight
import CapsetPaper.PartII.Clique.CoverRainbow
import CapsetPaper.PartII.Clique.Defs
import CapsetPaper.PartII.Clique.Families
import CapsetPaper.PartII.Clique.Petersen
import CapsetPaper.PartII.Colour.OmegaMono
import CapsetPaper.PartII.Colour.ResistanceDefs
import CapsetPaper.PartII.Colour.ResistanceMain
import CapsetPaper.PartII.Colour.SubcubicRes
import CapsetPaper.PartII.Colour.TwoTriangles
import CapsetPaper.PartII.KsDecomp.Defs
import CapsetPaper.PartII.KsDecomp.GlueCAT0
import CapsetPaper.PartII.KsDecomp.HypSpace
import CapsetPaper.PartII.KsDecomp.HypStrictNegType
import CapsetPaper.PartII.KsDecomp.Johnson73
import CapsetPaper.PartII.KsDecomp.PtolemyJ73
import CapsetPaper.PartII.KsDecomp.PtolemyJ73Defs
import CapsetPaper.PartII.KsDecomp.PtolemySixPt
import CapsetPaper.PartII.KsDecomp.StrictEquiv
import CapsetPaper.PartII.KsDecomp.StrictNegType
import CapsetPaper.PartII.KsDecomp.TriangleFreeConverse
import CapsetPaper.PartII.LineHard.ClassTwo
import CapsetPaper.PartII.LineHard.Defs
import CapsetPaper.PartII.LineHard.EulerPetersen
import CapsetPaper.PartII.LineHard.Hardness
import CapsetPaper.PartII.NegType.Defs
import CapsetPaper.PartII.NegType.Expander
import CapsetPaper.PartII.NegType.HRainbow
import CapsetPaper.PartII.NegType.NegType
import CapsetPaper.PartII.Random.CubicL
import CapsetPaper.PartII.Random.Defs
import CapsetPaper.PartII.Random.McDiarmid
import CapsetPaper.PartII.Random.RandomGraph
import CapsetPaper.PartII.Random.SevenLemmas
import CapsetPaper.PartII.Zhou.Basic
import CapsetPaper.PartII.Zhou.Entropy
import CapsetPaper.PartII.Zhou.Main
import CapsetPaper.PartII.Zhou.Profile
import CapsetPaper.PartIII.Stars.BaseSkels
import CapsetPaper.PartIII.Stars.BinPart
import CapsetPaper.PartIII.Stars.Cert
import CapsetPaper.PartIII.Stars.Chain
import CapsetPaper.PartIII.Stars.ChainDefs
import CapsetPaper.PartIII.Stars.ChainIter
import CapsetPaper.PartIII.Stars.Correspond
import CapsetPaper.PartIII.Stars.Defs
import CapsetPaper.PartIII.Stars.Lemma
import CapsetPaper.PartIII.Stars.Main
import CapsetPaper.PartIII.Stars.SmallTheta
import CapsetPaper.PartIII.Stars.ZhuDefs
import CapsetPaper.PartIII.Stars.ZhuMain

/-!
# Package version 2.5: everything

Imports the version 2.4 root `CapsetPaper`, `CapsetPaper.PartI.Proof.All`, every module added in package
version 2.5 and `CapsetPaper.V25.Tau`.  Building this module (`lake build CapsetPaper.V25.All`) builds these and all
their dependencies (3,013 modules) and checks that the added modules coexist with version 2.4 (no name collisions).
The bridges `CapsetPaper.OAIBridge.*`, `CapsetPaper.AllChecks`, the `Check` modules and the check files outside
`CapsetPaper/` are built or run separately (`README.md` §3).  The checks
`P2Check/FindProofsV25.lean` and `tools/axioms/TypeCheckV25.lean` import it.
-/
