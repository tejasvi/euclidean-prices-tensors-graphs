module

public import CapsetPaper.PartII.Seven.Box7.G156q.F4

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G156q.F4

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G156q

def lf_2_0 : Leaf :=
  { trace := [(0, 0, 1, 5), (0, 0, 3, 7), (0, 0, 4, 8), (0, 6, 0, 2), (0, 6, 7, 12)], lo := [(0, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (5, 8), (1, 1), (1, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1)], empty := false, rows := [(.tri 2 0 6, (9, 20)), (.tri 2 1 9, (2, 5)), (.tri 6 0 2, (1, 20)), (.epi [(5, 12), (0, 1), (0, 1), (1, 6), (5, 24), (5, 24)], (36, 25)), (.epi [(5, 24), (0, 1), (5, 24), (1, 6), (5, 12), (0, 1)], (72, 25)), (.epi [(5, 24), (5, 24), (0, 1), (1, 6), (0, 1), (5, 12)], (72, 25))] }

def leaves_2 : List Leaf := [lf_2_0]

theorem leaves_2_g0 : ∀ i < 1, 0 ≤ i → wleafOK ctx wp (boxes.getD (48 + i) []) (leaves_2.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_2_ok : ∀ i < 1, wleafOK ctx wp (boxes.getD (48 + i) []) (leaves_2.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_2_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G156q.F4

end
