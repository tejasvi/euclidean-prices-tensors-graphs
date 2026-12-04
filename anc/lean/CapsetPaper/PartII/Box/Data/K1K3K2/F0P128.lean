module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F0

/-! `K1K3K2_F015_e01_edge_sym_merged.jsonl`, part 128 (4 leaves) -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F0.P128

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.K1K3K2 CapsetPaper.PartII.Box.Data.K1K3K2.F0

def B : List (ℕ × QQ × QQ) := [(1, (3, 4), (7, 8)), (2, (3, 4), (7, 8)), (3, (3, 4), (7, 8)), (4, (7, 8), (1, 1)), (5, (0, 1), (1, 4)), (6, (0, 1), (1, 2)), (7, (1, 2), (1, 1)), (8, (1, 2), (3, 4)), (11, (0, 1), (1, 1)), (13, (0, 1), (1, 2)), (14, (0, 1), (1, 1))]

noncomputable def tree : BTree := (.node 11 (1, 2) (.node 14 (1, 2) (.leaf 0) (.leaf 1)) (.node 14 (1, 2) (.leaf 2) (.leaf 3)))

noncomputable def boxes : List (List (ℕ × QQ × QQ)) := [[(1, (3, 4), (7, 8)), (2, (3, 4), (7, 8)), (3, (3, 4), (7, 8)), (4, (7, 8), (1, 1)), (5, (0, 1), (1, 4)), (6, (0, 1), (1, 2)), (7, (1, 2), (1, 1)), (8, (1, 2), (3, 4)), (11, (0, 1), (1, 2)), (13, (0, 1), (1, 2)), (14, (0, 1), (1, 2))],
  [(1, (3, 4), (7, 8)), (2, (3, 4), (7, 8)), (3, (3, 4), (7, 8)), (4, (7, 8), (1, 1)), (5, (0, 1), (1, 4)), (6, (0, 1), (1, 2)), (7, (1, 2), (1, 1)), (8, (1, 2), (3, 4)), (11, (0, 1), (1, 2)), (13, (0, 1), (1, 2)), (14, (1, 2), (1, 1))],
  [(1, (3, 4), (7, 8)), (2, (3, 4), (7, 8)), (3, (3, 4), (7, 8)), (4, (7, 8), (1, 1)), (5, (0, 1), (1, 4)), (6, (0, 1), (1, 2)), (7, (1, 2), (1, 1)), (8, (1, 2), (3, 4)), (11, (1, 2), (1, 1)), (13, (0, 1), (1, 2)), (14, (0, 1), (1, 2))],
  [(1, (3, 4), (7, 8)), (2, (3, 4), (7, 8)), (3, (3, 4), (7, 8)), (4, (7, 8), (1, 1)), (5, (0, 1), (1, 4)), (6, (0, 1), (1, 2)), (7, (1, 2), (1, 1)), (8, (1, 2), (3, 4)), (11, (1, 2), (1, 1)), (13, (0, 1), (1, 2)), (14, (1, 2), (1, 1))]]

def numLeaves : ℕ := 4

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) (boxv B) tree = true := by decide +kernel

end CapsetPaper.PartII.Box.Data.K1K3K2.F0.P128

end
