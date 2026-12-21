import CapsetPaper.V25.All
import CapsetPaper.PartII.OddCycle.CaseI
import CapsetPaper.PartII.OddCycle.CaseII
import CapsetPaper.PartII.OddCycle.Certs.IIaK8
import CapsetPaper.PartII.OddCycle.Certs.InnerK6
import CapsetPaper.PartII.OddCycle.Certs.R39
import CapsetPaper.PartII.OddCycle.Certs.R39m2
import CapsetPaper.PartII.OddCycle.Certs.R39m3
import CapsetPaper.PartII.OddCycle.Certs.SmallIIam1
import CapsetPaper.PartII.OddCycle.Certs.SmallIIam2
import CapsetPaper.PartII.OddCycle.Certs.SmallIIam3
import CapsetPaper.PartII.OddCycle.Certs.SmallIIim1
import CapsetPaper.PartII.OddCycle.Certs.SmallIIim2disc
import CapsetPaper.PartII.OddCycle.Certs.SmallIm2
import CapsetPaper.PartII.OddCycle.Certs.SmallIm3
import CapsetPaper.PartII.OddCycle.Certs.Tri
import CapsetPaper.PartII.OddCycle.Corollary832
import CapsetPaper.PartII.OddCycle.Cycle
import CapsetPaper.PartII.OddCycle.Defs
import CapsetPaper.PartII.OddCycle.Frame
import CapsetPaper.PartII.OddCycle.H15
import CapsetPaper.PartII.OddCycle.K3K2
import CapsetPaper.PartII.OddCycle.Localize
import CapsetPaper.PartII.OddCycle.Main
import CapsetPaper.PartII.OddCycle.Region
import CapsetPaper.PartII.OddCycle.Regions
import CapsetPaper.PartII.OddCycle.SmallCases
import CapsetPaper.PartII.OddCycle.Theorem831
import CapsetPaper.PartII.OddCycle.WindowCert
import CapsetPaper.PartII.OddCycle.Windows
import CapsetPaper.PartII.Seven.Basic
import CapsetPaper.PartII.Seven.BoxBasic
import CapsetPaper.PartII.Seven.Cover
import CapsetPaper.PartII.Seven.Full
import CapsetPaper.PartII.Seven.Main
import CapsetPaper.PartII.Seven.PartI
import CapsetPaper.PartII.Seven.Subadd
import CapsetPaper.PartII.Seven.SubaddBasic
import CapsetPaper.PartII.Seven.WAssemble
import CapsetPaper.PartII.Seven.WBox
import CapsetPaper.PartII.Seven.WBoxC
import CapsetPaper.V26.Closed

/-!
# Package version 2.6: everything

Imports `CapsetPaper.V25.All` (the version 2.4 root, `CapsetPaper.PartI.Proof.All`, every module added in
package version 2.5 and `CapsetPaper.V25.Tau`), every hand-written module added in package version 2.6
(Theorem 8.31 and Corollary 8.32 in `PartII/OddCycle/`, Theorem 8.34 in `PartII/Seven/`; the generated
certificate modules come in through them) and `CapsetPaper.V26.Closed`.  `lake build CapsetPaper.V26.All` builds
these and their dependencies and checks that the added modules coexist with versions 2.4 and 2.5 (no name
collisions).  The bridges `CapsetPaper.OAIBridge.*`, `CapsetPaper.AllChecks`, the `Check` modules and the check
files outside `CapsetPaper/` are built or run separately (`README.md` §3).  `P2Check/FindProofsV26.lean` and
`tools/axioms/TypeCheckV26.lean` import it.
-/
