module

public import CapsetPaper.PartII.Box.Data.G5pend.Base

/-! `G5pend_F23_e23_edge.jsonl` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.G5pend.F3

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.G5pend

def ctx : Ctx where
  n := 6
  adj := adj
  ke := 9
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(1, (0, 1), (2, 1)), (2, (0, 1), (2, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))]

def tree : BTree := (.node 1 (1, 1) (.node 2 (1, 1) (.node 5 (1, 2) (.leaf 0) (.leaf 1)) (.node 5 (1, 2) (.leaf 2) (.leaf 3))) (.node 2 (1, 1) (.node 5 (1, 2) (.leaf 4) (.leaf 5)) (.node 5 (1, 2) (.leaf 6) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(1, (0, 1), (1, 1)), (2, (0, 1), (1, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))],
  [(1, (0, 1), (1, 1)), (2, (0, 1), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))],
  [(1, (0, 1), (1, 1)), (2, (1, 1), (2, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))],
  [(1, (0, 1), (1, 1)), (2, (1, 1), (2, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))],
  [(1, (1, 1), (2, 1)), (2, (0, 1), (1, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))],
  [(1, (1, 1), (2, 1)), (2, (0, 1), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))],
  [(1, (1, 1), (2, 1)), (2, (1, 1), (2, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))],
  [(1, (1, 1), (2, 1)), (2, (1, 1), (2, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (3, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (3, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide

theorem hN4 : ctx.N < 4096 := by decide

end CapsetPaper.PartII.Box.Data.G5pend.F3

end
