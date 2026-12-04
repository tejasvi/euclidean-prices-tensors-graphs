module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F3P94

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F3.P94

open CapsetPaper.PartII CapsetPaper.PartII.Box
open CapsetPaper.PartII.Box.Data.K1K3K2.F3

noncomputable def leaves_0 : List LeafC := [
  { trace := [], lo := [(1, 2), (0, 1), (1, 2), (0, 1), (0, 1), (1, 1), (0, 1), (1, 2), (1, 2), (1, 1), (0, 1), (0, 1), (0, 1), (1, 1), (0, 1)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], empty := false, rows := [(.old (.tri 10 11 14), (1, 2)), (.old (.tri 12 6 7), (1, 2)), (.old (.epi [(2, 7), (1, 7), (1, 7), (1, 7), (1, 7), (1, 7)]), (49, 8))] }]

theorem leaves_0_ok : ∀ i < 1, ctx.leafOKC chains (boxes.getD (40 * 0 + i) []) (leaves_0.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F3.P94

end
