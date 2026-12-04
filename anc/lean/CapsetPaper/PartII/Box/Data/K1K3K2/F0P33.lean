module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F0

/-! `K1K3K2_F015_e01_edge_sym_merged.jsonl`, part 33 (4 leaves) -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F0.P33

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.K1K3K2 CapsetPaper.PartII.Box.Data.K1K3K2.F0

def B : List (ℕ × QQ × QQ) := [(1, (3, 4), (1, 1)), (2, (3, 4), (1, 1)), (3, (1, 2), (3, 4)), (4, (1, 2), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (1, 2)), (7, (0, 1), (1, 2)), (8, (1, 2), (1, 1)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (1, 2), (5, 4))]

noncomputable def tree : BTree := (.node 4 (3, 4) (.leaf 0) (.node 5 (1, 2) (.leaf 1) (.node 8 (3, 4) (.leaf 2) (.leaf 3))))

noncomputable def boxes : List (List (ℕ × QQ × QQ)) := [[(1, (3, 4), (1, 1)), (2, (3, 4), (1, 1)), (3, (1, 2), (3, 4)), (4, (1, 2), (3, 4)), (5, (0, 1), (1, 1)), (6, (0, 1), (1, 2)), (7, (0, 1), (1, 2)), (8, (1, 2), (1, 1)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (1, 2), (5, 4))],
  [(1, (3, 4), (1, 1)), (2, (3, 4), (1, 1)), (3, (1, 2), (3, 4)), (4, (3, 4), (1, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 2)), (7, (0, 1), (1, 2)), (8, (1, 2), (1, 1)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (1, 2), (5, 4))],
  [(1, (3, 4), (1, 1)), (2, (3, 4), (1, 1)), (3, (1, 2), (3, 4)), (4, (3, 4), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 2)), (7, (0, 1), (1, 2)), (8, (1, 2), (3, 4)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (1, 2), (5, 4))],
  [(1, (3, 4), (1, 1)), (2, (3, 4), (1, 1)), (3, (1, 2), (3, 4)), (4, (3, 4), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 2)), (7, (0, 1), (1, 2)), (8, (3, 4), (1, 1)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (1, 2), (5, 4))]]

def numLeaves : ℕ := 4

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) (boxv B) tree = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F0.P33

end
