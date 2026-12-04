module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P198

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F0.P198

open CapsetPaper.PartII CapsetPaper.PartII.Box
open CapsetPaper.PartII.Box.Data.K1K3K2.F0

noncomputable def leaves_0 : List LeafC := [
  { trace := [(1, 0, 3, 7), (0, 5, 7, 10), (2, 5, 7, 10), (0, 6, 7, 12), (0, 11, 9, 13), (1, 11, 9, 13), (0, 14, 7, 8)], lo := [(1, 1), (0, 1), (0, 1), (1, 2), (0, 1), (1, 1), (0, 1), (0, 1), (1, 2), (1, 2), (1, 2), (1, 1), (0, 1), (0, 1), (0, 1)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (3, 2), (3, 2), (1, 2), (1, 1), (1, 1), (1, 1), (3, 2), (1, 1), (1, 2), (3, 2)], empty := false, rows := [(.old (.tri 8 6 13), (1, 3)), (.old (.tri 8 7 14), (1, 3)), (.old (.epi [(3, 14), (1, 7), (3, 14), (1, 7), (1, 7), (1, 7)]), (49, 12)), (.old (.epi [(2, 7), (0, 1), (1, 7), (2, 7), (2, 7), (0, 1)]), (49, 32)), (.old (.epi [(0, 1), (0, 1), (3, 7), (2, 7), (2, 7), (0, 1)]), (49, 96))] },
  { trace := [(1, 0, 3, 7), (0, 5, 7, 10), (2, 5, 7, 10), (0, 6, 7, 12), (0, 14, 7, 8)], lo := [(1, 1), (0, 1), (0, 1), (1, 2), (0, 1), (1, 1), (0, 1), (0, 1), (1, 2), (0, 1), (1, 2), (1, 1), (0, 1), (1, 2), (0, 1)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (3, 2), (3, 2), (1, 2), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], empty := false, rows := [(.old (.epi [(2, 7), (0, 1), (1, 7), (2, 7), (2, 7), (0, 1)]), (49, 16)), (.old (.epi [(2, 7), (2, 7), (1, 7), (0, 1), (0, 1), (2, 7)]), (49, 16))] }]

theorem leaves_0_ok : ∀ i < 2, ctx.leafOKC chains (boxes.getD (40 * 0 + i) []) (leaves_0.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F0.P198

end
