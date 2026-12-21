module

public import CapsetPaper.PartII.Seven.Box7.G404.F3

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G404.F3

open CapsetPaper.PartII CapsetPaper.PartII.Box

def lf_4_0 : Leaf :=
  { trace := [(0, 1, 0, 6), (0, 1, 3, 12), (0, 1, 5, 14), (0, 11, 1, 2), (0, 13, 1, 4), (0, 17, 2, 5), (0, 20, 4, 5)], lo := [(0, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1), (20, 21), (1, 1), (0, 1), (20, 21), (0, 1), (0, 1), (0, 1), (0, 1), (2, 7), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], empty := false, rows := [(.tri 2 0 7, (1, 3)), (.tri 2 1 11, (1, 3)), (.tri 4 1 13, (1, 3)), (.tri 5 0 10, (1, 3)), (.tri 9 6 13, (1, 3)), (.tri 14 6 10, (1, 3)), (.tri 16 15 18, (1, 3)), (.tri 16 17 20, (1, 3)), (.tri 19 18 20, (1, 3)), (.epi [(2, 13), (2, 13), (2, 13), (1, 13), (2, 13), (2, 13), (2, 13)], (169, 24))] }

def leaves_4 : List Leaf := [lf_4_0]

theorem leaves_4_g0 : ∀ i < 1, 0 ≤ i → ctx.leafOK (boxes.getD (96 + i) []) (leaves_4.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_4_ok : ∀ i < 1, ctx.leafOK (boxes.getD (96 + i) []) (leaves_4.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_4_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G404.F3

end
