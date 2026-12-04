module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F3P79

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F3.P79

open CapsetPaper.PartII CapsetPaper.PartII.Box
open CapsetPaper.PartII.Box.Data.K1K3K2.F3

noncomputable def leaves_0 : List LeafC := [
  { trace := [(0, 11, 9, 13), (0, 14, 12, 13)], lo := [(1, 2), (1, 2), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1), (1, 2), (1, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (3, 2), (1, 1), (1, 2), (3, 2)], empty := false, rows := [(.old (.tri 1 0 5), (1, 7)), (.old (.tri 12 13 14), (1, 2)), (.old (.mc 1 6 2), (1, 7)), (.old (.mc 2 5 3), (1, 7)), (.old (.mc 5 13 2), (3, 7)), (.old (.mc 6 11 3), (3, 7)), (.old (.pt 0 9 1 6 2 5), (1, 7)), (.old (.pt 8 9 5 13 6 11), (3, 7)), (.old (.epi [(2, 7), (1, 7), (1, 7), (1, 7), (1, 7), (1, 7)]), (49, 8))] }]

theorem leaves_0_ok : ∀ i < 1, ctx.leafOKC chains (boxes.getD (40 * 0 + i) []) (leaves_0.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F3.P79

end
