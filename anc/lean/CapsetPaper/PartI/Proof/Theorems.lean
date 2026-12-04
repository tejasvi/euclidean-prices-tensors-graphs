module

public import CapsetPaper.PartI.Proof.TheoremAB
public import CapsetPaper.PartI.Euclid.TripodBound

/-!
# Theorems A and B

From `ConeCert` (a premise of both statements): the assembly (`theoremA_of_lemma5_2`,
`theoremB_of_lemma5_2`, with Theorem 4.6 from Corollary 3.3) and Lemma 5.2
(`Euclid.lemma_5_2`).
-/

@[expose] public section

namespace CapsetPaper.PartI

universe u

/-- **Theorem A** (computer-assisted: premise `ConeCert`). -/
theorem theoremA : TheoremA.{u} := theoremA_of_lemma5_2 Euclid.lemma_5_2

/-- **Theorem B** (computer-assisted: premise `ConeCert`). -/
theorem theoremB : TheoremB.{u} := theoremB_of_lemma5_2 Euclid.lemma_5_2

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.theoremA
#print axioms CapsetPaper.PartI.theoremB
