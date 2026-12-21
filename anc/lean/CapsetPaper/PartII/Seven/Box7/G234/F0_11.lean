module

public import CapsetPaper.PartII.Seven.Box7.G234.F0

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G234.F0

open CapsetPaper.PartII CapsetPaper.PartII.Box

def lf_11_0 : Leaf :=
  { trace := [(0, 6, 0, 1), (0, 6, 10, 14), (0, 9, 0, 4), (0, 9, 10, 20), (0, 12, 1, 3), (0, 12, 6, 8), (0, 12, 14, 19), (0, 18, 3, 4), (0, 18, 19, 20)], lo := [(0, 1), (0, 1), (1, 1), (1, 1), (0, 1), (20, 21), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)], hi := [(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], empty := false, rows := [(.tri 3 1 12, (4, 7)), (.tri 10 6 14, (1, 4)), (.tri 14 1 5, (1, 14)), (.epi [(0, 1), (6, 13), (0, 1), (0, 1), (4, 13), (0, 1), (3, 13)], (169, 144)), (.epi [(6, 13), (0, 1), (0, 1), (0, 1), (2, 13), (2, 13), (3, 13)], (169, 168)), (.epi [(0, 1), (3, 13), (3, 13), (0, 1), (4, 13), (0, 1), (3, 13)], (169, 144)), (.epi [(3, 13), (0, 1), (3, 13), (0, 1), (0, 1), (4, 13), (3, 13)], (169, 168)), (.epi [(0, 1), (0, 1), (6, 13), (0, 1), (1, 13), (3, 13), (3, 13)], (169, 252)), (.epi [(3, 13), (0, 1), (3, 13), (0, 1), (1, 13), (3, 13), (3, 13)], (169, 84))] }

def leaves_11 : List Leaf := [lf_11_0]

theorem leaves_11_g0 : ∀ i < 1, 0 ≤ i → ctx.leafOK (boxes.getD (264 + i) []) (leaves_11.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_11_ok : ∀ i < 1, ctx.leafOK (boxes.getD (264 + i) []) (leaves_11.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_11_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G234.F0

end
