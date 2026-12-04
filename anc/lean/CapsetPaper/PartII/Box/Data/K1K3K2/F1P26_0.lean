module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F1P26

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F1.P26

open CapsetPaper.PartII CapsetPaper.PartII.Box
open CapsetPaper.PartII.Box.Data.K1K3K2.F1

noncomputable def leaves_0 : List LeafC := [
  { trace := [(1, 1, 4, 11), (0, 5, 7, 10), (2, 5, 7, 10), (0, 14, 7, 8)], lo := [(1, 2), (1, 1), (0, 1), (1, 2), (1, 2), (1, 1), (0, 1), (0, 1), (1, 2), (0, 1), (1, 2), (0, 1), (0, 1), (0, 1), (1, 2)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (3, 2), (1, 1), (1, 2), (1, 1), (1, 1), (1, 1), (1, 2), (1, 1), (1, 1), (3, 2)], empty := false, rows := [(.old (.tri 12 6 7), (1, 2)), (.old (.epi [(2, 7), (1, 7), (2, 7), (1, 7), (1, 7), (0, 1)]), (49, 8))] }]

theorem leaves_0_ok : ∀ i < 1, ctx.leafOKC chains (boxes.getD (40 * 0 + i) []) (leaves_0.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F1.P26

end
