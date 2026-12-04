module

public import CapsetPaper.PartII.Box.Data.bowtiepend.Base

/-! `bowtiepend_F14_e14_edge.jsonl` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.bowtiepend.F4

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.bowtiepend

def ctx : Ctx where
  n := 6
  adj := adj
  ke := 7
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(0, (0, 1), (1, 1)), (3, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))]

def tree : BTree := (.node 0 (1, 2) (.node 3 (1, 2) (.node 5 (1, 2) (.leaf 0) (.leaf 1)) (.node 5 (1, 2) (.leaf 2) (.leaf 3))) (.node 3 (1, 2) (.node 5 (1, 2) (.leaf 4) (.leaf 5)) (.node 5 (1, 2) (.leaf 6) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(0, (0, 1), (1, 2)), (3, (0, 1), (1, 2)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))],
  [(0, (0, 1), (1, 2)), (3, (0, 1), (1, 2)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))],
  [(0, (0, 1), (1, 2)), (3, (1, 2), (1, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))],
  [(0, (0, 1), (1, 2)), (3, (1, 2), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))],
  [(0, (1, 2), (1, 1)), (3, (0, 1), (1, 2)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))],
  [(0, (1, 2), (1, 1)), (3, (0, 1), (1, 2)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))],
  [(0, (1, 2), (1, 1)), (3, (1, 2), (1, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))],
  [(0, (1, 2), (1, 1)), (3, (1, 2), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (2, 1)), (10, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (14, (0, 1), (2, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide

theorem hN4 : ctx.N < 4096 := by decide

end CapsetPaper.PartII.Box.Data.bowtiepend.F4

end
