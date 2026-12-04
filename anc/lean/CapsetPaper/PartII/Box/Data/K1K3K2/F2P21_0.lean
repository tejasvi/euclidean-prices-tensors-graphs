module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P21

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F2.P21

open CapsetPaper.PartII CapsetPaper.PartII.Box
open CapsetPaper.PartII.Box.Data.K1K3K2.F2

noncomputable def leaves_0 : List LeafC := [
  { trace := [], lo := [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (0, 1)], hi := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1)], empty := false, rows := [(.old (.epi [(101919, 504472), (150317, 504472), (101919, 504472), (0, 1), (0, 1), (150317, 504472)]), (2072537462268191, 1125899906842624)), (.old (.epi [(133401, 660302), (0, 1), (133401, 660302), (98375, 330151), (98375, 330151), (0, 1)]), (4440780790234011, 2251799813685248)), (.old (.epi [(133401, 660302), (98375, 330151), (133401, 660302), (0, 1), (0, 1), (98375, 330151)]), (5206418144051751, 2251799813685248))] }]

theorem leaves_0_ok : ∀ i < 1, ctx.leafOKC chains (boxes.getD (40 * 0 + i) []) (leaves_0.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F2.P21

end
