module

public import CapsetPaper.PartI.Statements
public import CapsetPaper.PartII.Statements
public import CapsetPaper.PartIII.Statements
public import CapsetPaper.Metric.Library
public import CapsetPaper.Hyp.PartI
public import CapsetPaper.Hyp.PartII
public import CapsetPaper.CompHyp.ConeCert
public import CapsetPaper.CompHyp.Search4D
public import CapsetPaper.CompHyp.B45

/-!
# Index of the statements of Paper II (statement phase)

Every numbered result of the paper "Euclidean prices for tensors and graphs" (frozen version f62ccabc) is stated as a
`Prop` in the `Statements` file of its part; the named preprint hypotheses H1–H15 are in `CapsetPaper.Hyp`, and the
three computational hypotheses (`ConeCert`, `Search4D`, `B45Unsat`) in `CapsetPaper.CompHyp`. The classical results
the proofs will need are stated in `CapsetPaper.Metric.Library`. Stage 1 (Lemma 6.1, the §7.3 criterion, the
derivative range of Lemma 5.2) is proved in `CapsetPaper.Staircase`, `CapsetPaper.TreeCriterion` and
`CapsetPaper.HarmonicMean`.
-/

