module

public import CapsetPaper.PartII.Seven.Box7.G40q.F1

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G40q.F1

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G40q

def lf_1_0 : LeafC :=
  { trace := [(0, 5, 0, 1), (0, 5, 8, 11), (0, 6, 0, 2), (0, 6, 8, 13), (0, 9, 1, 2), (0, 9, 11, 13), (0, 10, 1, 3), (0, 10, 5, 7), (0, 10, 11, 14), (0, 12, 2, 3), (0, 12, 13, 14)], lo := [(0, 1), (0, 1), (20, 21), (20, 21), (1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (2, 7), (0, 1)], hi := [(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1)], empty := false, rows := [(.old (.tri 2 0 6), (7, 12)), (.old (.tri 3 0 7), (1, 48)), (.old (.tri 13 12 14), (1, 3)), (.old (.mc 0 14 2), (41, 48)), (.old (.mc 3 8 2), (41, 48)), (.old (.pt 7 4 0 14 3 8), (41, 48)), (.old (.epi [(5, 26), (7, 26), (0, 1), (1, 13), (2, 13), (4, 13)]), (169, 24))] }

def leaves_1 : List LeafC := [lf_1_0]

theorem leaves_1_g0 : ∀ i < 1, 0 ≤ i → wleafOKC ctx wp [] (boxes.getD (24 + i) []) (leaves_1.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_1_ok : ∀ i < 1, wleafOKC ctx wp [] (boxes.getD (24 + i) []) (leaves_1.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_1_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G40q.F1

end
