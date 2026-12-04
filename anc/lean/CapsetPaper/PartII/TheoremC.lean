module

public import CapsetPaper.PartII.Cor87
public import CapsetPaper.PartII.G10

/-!
# Theorem C

Corollary 8.7 (all graphs with at most six vertices) and Theorem 8.12 (iii) (`C̄₇`, `C̄₉`, `C̄₁₁`,
`C̄₁₃`, `C̄₁₅`).
-/

@[expose] public section

namespace CapsetPaper

open PartII

universe u

/-- **Theorem C** (`thm:D`). -/
theorem theoremC : TheoremC.{u} := by
  intro K _ hcalc hgeod hcat hR hZ hW
  exact ⟨fun V _ _ G _ hcard => corollary_8_7 K hcalc hgeod hcat hR hZ V G hcard (fun _ => hW),
    theorem_8_11_iii K hcalc hgeod hcat hR hZ⟩

end CapsetPaper

end
