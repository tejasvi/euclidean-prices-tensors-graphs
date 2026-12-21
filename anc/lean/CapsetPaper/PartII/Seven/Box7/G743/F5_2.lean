module

public import CapsetPaper.PartII.Seven.Box7.G743.F5

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G743.F5

open CapsetPaper.PartII CapsetPaper.PartII.Box

def lf_2_0 : Leaf :=
  { trace := [(0, 0, 1, 6), (0, 0, 4, 9), (0, 2, 0, 7), (0, 2, 4, 16), (0, 17, 2, 5), (0, 17, 7, 10), (0, 20, 4, 5)], lo := [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (7, 13), (1, 1), (1, 1), (0, 1), (7, 13), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], empty := false, rows := [(.tri 1 0 6, (1, 3)), (.tri 2 1 11, (1, 9)), (.tri 7 0 2, (4, 9)), (.tri 7 6 11, (2, 9)), (.tri 16 15 18, (2, 9)), (.tri 16 17 20, (4, 9)), (.tri 17 15 19, (1, 9)), (.tri 19 18 20, (1, 3)), (.mc 3 10 1, (2, 9)), (.mc 5 9 1, (2, 9)), (.epi [(7, 45), (7, 45), (7, 45), (1, 15), (7, 45), (7, 45), (7, 45)], (225, 28))] }

def leaves_2 : List Leaf := [lf_2_0]

theorem leaves_2_g0 : ∀ i < 1, 0 ≤ i → ctx.leafOK (boxes.getD (48 + i) []) (leaves_2.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_2_ok : ∀ i < 1, ctx.leafOK (boxes.getD (48 + i) []) (leaves_2.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_2_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G743.F5

end
