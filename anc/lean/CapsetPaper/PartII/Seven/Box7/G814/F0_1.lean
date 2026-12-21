module

public import CapsetPaper.PartII.Seven.Box7.G814.F0

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G814.F0

open CapsetPaper.PartII CapsetPaper.PartII.Box

def lf_1_0 : Leaf :=
  { trace := [(0, 15, 2, 3), (0, 18, 3, 4), (0, 18, 8, 9), (0, 20, 4, 5), (0, 20, 9, 10)], lo := [(1, 1), (1, 1), (0, 1), (4, 7), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (4, 7), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], empty := false, rows := [(.tri 3 4 18, (13, 28)), (.tri 5 4 20, (3, 28)), (.tri 12 11 15, (4, 7)), (.tri 14 6 10, (2, 7)), (.tri 19 18 20, (5, 28)), (.mc 0 15 2, (1, 7)), (.mc 2 8 1, (1, 7)), (.mc 3 7 3, (1, 7)), (.mc 3 14 2, (3, 28)), (.mc 5 12 2, (3, 28)), (.pt 2 8 3 7 0 15, (1, 7)), (.pt 19 1 3 14 5 12, (3, 28)), (.epi [(4, 27), (4, 27), (4, 27), (4, 27), (1, 9), (4, 27), (4, 27)], (729, 112)), (.epi [(0, 1), (2, 9), (0, 1), (2, 9), (1, 9), (0, 1), (4, 9)], (81, 224)), (.epi [(0, 1), (2, 9), (0, 1), (2, 9), (1, 9), (4, 9), (0, 1)], (243, 224)), (.epi [(2, 9), (2, 9), (0, 1), (2, 9), (1, 9), (0, 1), (2, 9)], (81, 56)), (.epi [(2, 9), (4, 9), (0, 1), (0, 1), (1, 9), (0, 1), (2, 9)], (81, 112))] }

def leaves_1 : List Leaf := [lf_1_0]

theorem leaves_1_g0 : ∀ i < 1, 0 ≤ i → ctx.leafOK (boxes.getD (24 + i) []) (leaves_1.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_1_ok : ∀ i < 1, ctx.leafOK (boxes.getD (24 + i) []) (leaves_1.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_1_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G814.F0

end
