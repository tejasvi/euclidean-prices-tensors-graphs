module

public import CapsetPaper.Metric.Proof.Hull
public import CapsetPaper.PartI.Statements

/-!
# Lemma 3.1: proof

`lemma3_1 : Lemma3_1`, from `Geom.hadamard_fw_min_in_hull` (`CapsetPaper/Metric/Proof/Hull.lean`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open CapsetPaper.Geom

universe u

theorem lemma3_1 : Lemma3_1.{u} := by
  intro Y _ hHad x w hw
  haveI := hHad.2
  exact hadamard_fw_min_in_hull hHad.1 x hw

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.lemma3_1
