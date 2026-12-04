module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F3

/-! `K1K3K2_F015_e23_edge_sym.jsonl`, part 85 (3 leaves) -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F3.P85

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.K1K3K2 CapsetPaper.PartII.Box.Data.K1K3K2.F3

def B : List (ℕ × QQ × QQ) := [(0, (1, 2), (1, 1)), (1, (0, 1), (1, 1)), (2, (0, 1), (1, 2)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (1, 1), (2, 1)), (6, (0, 1), (2, 1)), (7, (1, 2), (2, 1)), (8, (1, 2), (1, 1)), (11, (0, 1), (1, 1)), (13, (0, 1), (2, 1)), (14, (0, 1), (2, 1))]

noncomputable def tree : BTree := (.node 13 (1, 2) (.node 1 (1, 2) (.leaf 0) (.leaf 1)) (.leaf 2))

noncomputable def boxes : List (List (ℕ × QQ × QQ)) := [[(0, (1, 2), (1, 1)), (1, (0, 1), (1, 2)), (2, (0, 1), (1, 2)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (1, 1), (2, 1)), (6, (0, 1), (2, 1)), (7, (1, 2), (2, 1)), (8, (1, 2), (1, 1)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (0, 1), (2, 1))],
  [(0, (1, 2), (1, 1)), (1, (1, 2), (1, 1)), (2, (0, 1), (1, 2)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (1, 1), (2, 1)), (6, (0, 1), (2, 1)), (7, (1, 2), (2, 1)), (8, (1, 2), (1, 1)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (0, 1), (2, 1))],
  [(0, (1, 2), (1, 1)), (1, (0, 1), (1, 1)), (2, (0, 1), (1, 2)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (1, 1), (2, 1)), (6, (0, 1), (2, 1)), (7, (1, 2), (2, 1)), (8, (1, 2), (1, 1)), (11, (0, 1), (1, 1)), (13, (1, 2), (2, 1)), (14, (0, 1), (2, 1))]]

def numLeaves : ℕ := 3

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) (boxv B) tree = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F3.P85

end
