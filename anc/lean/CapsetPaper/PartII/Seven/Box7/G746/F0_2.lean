module

public import CapsetPaper.PartII.Seven.Box7.G746.F0

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G746.F0

open CapsetPaper.PartII CapsetPaper.PartII.Box

def lf_2_0 : Leaf :=
  { trace := [(0, 8, 0, 3), (0, 15, 2, 3), (0, 18, 3, 4), (0, 19, 3, 5)], lo := [(0, 1), (1, 1), (0, 1), (7, 13), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1), (7, 13), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (3, 1), (1, 1), (3, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], empty := false, rows := [(.tri 3 0 8, (1, 3)), (.tri 3 2 15, (1, 3)), (.tri 12 13 18, (1, 3)), (.tri 12 14 19, (1, 3)), (.epi [(7, 15), (0, 1), (7, 15), (0, 1), (1, 15), (0, 1), (0, 1)], (75, 49)), (.epi [(0, 1), (7, 30), (0, 1), (7, 30), (1, 15), (7, 30), (7, 30)], (150, 49)), (.epi [(7, 45), (7, 45), (7, 45), (7, 45), (1, 15), (7, 45), (7, 45)], (675, 196))] }

def leaves_2 : List Leaf := [lf_2_0]

theorem leaves_2_g0 : ∀ i < 1, 0 ≤ i → ctx.leafOK (boxes.getD (48 + i) []) (leaves_2.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_2_ok : ∀ i < 1, ctx.leafOK (boxes.getD (48 + i) []) (leaves_2.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_2_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G746.F0

end
