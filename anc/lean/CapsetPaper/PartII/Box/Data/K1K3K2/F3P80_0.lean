module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F3P80

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F3.P80

open CapsetPaper.PartII CapsetPaper.PartII.Box
open CapsetPaper.PartII.Box.Data.K1K3K2.F3

noncomputable def leaves_0 : List LeafC := [
  { trace := [(0, 6, 8, 13), (0, 11, 9, 13), (0, 14, 12, 13)], lo := [(1, 2), (1, 2), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1), (1, 2), (1, 2), (1, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1), (3, 2), (1, 1), (1, 2), (3, 2)], empty := false, rows := [(.old (.tri 10 5 7), (1, 2)), (.old (.mc 10 13 3), (1, 2)), (.old (.mc 11 12 0), (1, 2)), (.old (.pt 11 12 14 9 10 13), (1, 2)), (.old (.epi [(2, 7), (1, 7), (1, 7), (1, 7), (1, 7), (1, 7)]), (49, 8))] }]

theorem leaves_0_ok : ∀ i < 1, ctx.leafOKC chains (boxes.getD (40 * 0 + i) []) (leaves_0.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F3.P80

end
