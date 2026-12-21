module

public import CapsetPaper.PartII.Seven.Basic

/-!
# A map attaining a value of `L` (Theorem 8.34 (ii))

`ColOK c`: the map `c.colour` has `ω(w₀₁, w₀₂, w₁₂) = c.L`; then `c.L ≤ L(G)` for the graph of `c`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

open CapsetPaper.PartII

/-- The map `c.colour` attains the value `c.L`. -/
def ColOK (c : IdCert 7) : Bool := ωQ (c.weight 0 1) (c.weight 0 2) (c.weight 1 2) == c.L

theorem L_ge_of_colOK (c : IdCert 7) (h : ColOK c = true) :
    (c.L : ℝ) ≤ L (ofEdges 7 c.edges) := by
  have hl := le_L (ofEdges 7 c.edges) c.col
  rw [c.crossWeight_eq, c.crossWeight_eq, c.crossWeight_eq, ω_natCast, beq_iff_eq.mp h] at hl
  exact hl

end CapsetPaper.PartII.Seven

end
