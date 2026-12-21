module

public import CapsetPaper.PartII.Seven.Box7.G444q.F0

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G444q.F0

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G444q

def lf_1_0 : Leaf :=
  { trace := [(0, 9, 5, 6), (0, 10, 5, 7)], lo := [(0, 1), (1, 1), (1, 1), (3, 5), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)], empty := false, rows := [(.tri 2 1 9, (1, 24)), (.tri 2 4 13, (1, 4)), (.tri 7 0 3, (2, 3)), (.tri 12 9 10, (1, 12)), (.mc 2 11 2, (1, 8)), (.mc 4 9 1, (1, 8)), (.pt 4 9 13 1 2 11, (1, 8)), (.epi [(0, 1), (3, 7), (0, 1), (3, 14), (1, 7), (3, 14)], (98, 27)), (.epi [(3, 7), (0, 1), (0, 1), (3, 14), (1, 7), (3, 14)], (49, 216)), (.epi [(3, 7), (0, 1), (3, 14), (0, 1), (1, 7), (3, 14)], (49, 72)), (.epi [(3, 14), (3, 14), (0, 1), (3, 14), (1, 7), (3, 14)], (98, 27))] }

def lf_1_1 : Leaf :=
  { trace := [], lo := [(0, 1), (1, 1), (1, 1), (3, 5), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], empty := false, rows := [(.tri 3 0 7, (1, 6)), (.tri 7 0 3, (5, 6)), (.epi [(0, 1), (3, 7), (0, 1), (3, 14), (1, 7), (3, 14)], (49, 18)), (.epi [(3, 14), (3, 14), (0, 1), (3, 14), (1, 7), (3, 14)], (49, 9))] }

def leaves_1 : List Leaf := [lf_1_0, lf_1_1]

theorem leaves_1_g0 : ∀ i < 2, 0 ≤ i → wleafOK ctx wp (boxes.getD (24 + i) []) (leaves_1.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_1_ok : ∀ i < 2, wleafOK ctx wp (boxes.getD (24 + i) []) (leaves_1.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 2
  · exact leaves_1_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G444q.F0

end
