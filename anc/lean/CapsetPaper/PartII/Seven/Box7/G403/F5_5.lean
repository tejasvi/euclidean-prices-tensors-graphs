module

public import CapsetPaper.PartII.Seven.Box7.G403.F5

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G403.F5

open CapsetPaper.PartII CapsetPaper.PartII.Box

def lf_5_0 : Leaf :=
  { trace := [(0, 0, 1, 6), (0, 0, 3, 8), (0, 0, 4, 9), (0, 7, 0, 2), (0, 7, 9, 16), (0, 17, 2, 5), (0, 20, 4, 5)], lo := [(0, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (20, 21), (1, 1), (1, 1), (20, 21), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], empty := false, rows := [(.tri 2 0 7, (1, 3)), (.tri 2 1 11, (1, 3)), (.tri 5 0 10, (1, 3)), (.tri 10 6 14, (2, 3)), (.tri 16 15 18, (1, 3)), (.tri 16 17 20, (1, 3)), (.tri 19 18 20, (1, 3)), (.epi [(2, 13), (2, 13), (2, 13), (1, 13), (2, 13), (2, 13), (2, 13)], (169, 24))] }

def leaves_5 : List Leaf := [lf_5_0]

theorem leaves_5_g0 : ∀ i < 1, 0 ≤ i → ctx.leafOK (boxes.getD (120 + i) []) (leaves_5.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_5_ok : ∀ i < 1, ctx.leafOK (boxes.getD (120 + i) []) (leaves_5.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_5_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G403.F5

end
