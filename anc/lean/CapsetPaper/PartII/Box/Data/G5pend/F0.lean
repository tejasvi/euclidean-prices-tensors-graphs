module

public import CapsetPaper.PartII.Box.Data.G5pend.Base

/-! `G5pend_F01_e01_edge.jsonl` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.G5pend.F0

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.G5pend

def ctx : Ctx where
  n := 6
  adj := adj
  ke := 0
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(1, (0, 1), (2, 1)), (2, (0, 1), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))]

def tree : BTree := (.node 2 (4, 7) (.node 6 (4, 7) (.node 1 (1, 1) (.leaf 0) (.leaf 1)) (.node 1 (4, 7) (.leaf 2) (.leaf 3))) (.node 1 (1, 1) (.node 6 (4, 7) (.leaf 4) (.leaf 6)) (.node 6 (4, 7) (.leaf 5) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(1, (0, 1), (1, 1)), (2, (0, 1), (4, 7)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (4, 7)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))],
  [(1, (1, 1), (2, 1)), (2, (0, 1), (4, 7)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (4, 7)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))],
  [(1, (0, 1), (4, 7)), (2, (0, 1), (4, 7)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (4, 7), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))],
  [(1, (4, 7), (2, 1)), (2, (0, 1), (4, 7)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (4, 7), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))],
  [(1, (0, 1), (1, 1)), (2, (4, 7), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (4, 7)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))],
  [(1, (1, 1), (2, 1)), (2, (4, 7), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (4, 7)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))],
  [(1, (0, 1), (1, 1)), (2, (4, 7), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (4, 7), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))],
  [(1, (1, 1), (2, 1)), (2, (4, 7), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (4, 7), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (2, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide

theorem hN4 : ctx.N < 4096 := by decide

end CapsetPaper.PartII.Box.Data.G5pend.F0

end
