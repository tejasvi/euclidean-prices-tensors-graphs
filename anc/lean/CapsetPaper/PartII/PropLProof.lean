module

public import CapsetPaper.PartII.PropLStatement
public import CapsetPaper.PartII.PropLMax

/-!
# Proposition 8.10 (Proposition L): proof of the statement file

`proposition_L : Proposition_L` (the statement of `PartII/PropLStatement.lean`), from `propL`
(`PartII/PropL.lean`) and `propL_maximizers` (`PartII/PropLMax.lean`, which states the maximizers
with the statement file's `IsCycArc`).
-/

@[expose] public section

namespace CapsetPaper.PartII

/-- **Proposition 8.10** (Proposition L, `gr:prop:Lcbar`): `Proposition_L` holds (no hypotheses;
the lower bound is Lemma 8.9). -/
theorem proposition_L : Proposition_L := fun m hm =>
  ⟨propL m hm, fun π => propL_maximizers m hm π⟩

end CapsetPaper.PartII

end

#print axioms CapsetPaper.PartII.proposition_L
