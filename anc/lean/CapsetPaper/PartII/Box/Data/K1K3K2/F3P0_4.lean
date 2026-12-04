module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F3P0

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F3.P0

open CapsetPaper.PartII CapsetPaper.PartII.Box
open CapsetPaper.PartII.Box.Data.K1K3K2.F3

noncomputable def leaves_4 : List LeafC := [
  { trace := [(0, 6, 7, 12), (0, 11, 5, 8), (1, 11, 5, 8), (0, 14, 7, 8)], lo := [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 2), (0, 1), (0, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 2), (0, 1)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (3, 2), (1, 2), (1, 2), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (1, 1)], empty := false, rows := [(.old (.tri 8 7 14), (1, 7)), (.old (.mc 1 6 3), (2, 7)), (.old (.mc 2 5 3), (2, 7)), (.old (.mc 0 10 1), (1, 7)), (.old (.mc 3 8 1), (2, 7)), (.old (.pt 0 9 1 6 2 5), (2, 7)), (.sqt 4 (1, 1), (1, 14)), (.old (.epi [(2, 7), (1, 7), (1, 7), (1, 7), (1, 7), (1, 7)]), (7, 4)), (.old (.epi [(2, 7), (1, 7), (1, 7), (1, 7), (0, 1), (2, 7)]), (7, 4)), (.old (.epi [(0, 1), (0, 1), (3, 7), (2, 7), (2, 7), (0, 1)]), (7, 24)), (.old (.epi [(3, 14), (0, 1), (3, 14), (2, 7), (2, 7), (0, 1)]), (7, 3))] }]

theorem leaves_4_ok : ∀ i < 1, ctx.leafOKC chains (boxes.getD (40 * 4 + i) []) (leaves_4.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F3.P0

end
