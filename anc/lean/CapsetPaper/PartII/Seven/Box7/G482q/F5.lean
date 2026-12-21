module

public import CapsetPaper.PartII.Seven.Box7.G482q.Base

/-! `G7.482q_F45_e45_edge.jsonl.xz` (8 leaves). -/

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G482q.F5

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G482q

def ctx : Ctx where
  n := 6
  adj := adj
  ke := 14
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(3, (0, 1), (2, 1)), (4, (0, 1), (1, 1)), (7, (0, 1), (1, 1)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))]

def tree : BTree := (.node 3 (1, 1) (.node 4 (1, 2) (.node 7 (1, 2) (.leaf 0) (.leaf 1)) (.node 7 (1, 2) (.leaf 2) (.leaf 3))) (.node 4 (1, 2) (.node 7 (1, 2) (.leaf 4) (.leaf 5)) (.node 7 (1, 2) (.leaf 6) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(3, (0, 1), (1, 1)), (4, (0, 1), (1, 2)), (7, (0, 1), (1, 2)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))],
  [(3, (0, 1), (1, 1)), (4, (0, 1), (1, 2)), (7, (1, 2), (1, 1)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))],
  [(3, (0, 1), (1, 1)), (4, (1, 2), (1, 1)), (7, (0, 1), (1, 2)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))],
  [(3, (0, 1), (1, 1)), (4, (1, 2), (1, 1)), (7, (1, 2), (1, 1)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))],
  [(3, (1, 1), (2, 1)), (4, (0, 1), (1, 2)), (7, (0, 1), (1, 2)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))],
  [(3, (1, 1), (2, 1)), (4, (0, 1), (1, 2)), (7, (1, 2), (1, 1)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))],
  [(3, (1, 1), (2, 1)), (4, (1, 2), (1, 1)), (7, (0, 1), (1, 2)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))],
  [(3, (1, 1), (2, 1)), (4, (1, 2), (1, 1)), (7, (1, 2), (1, 1)), (8, (0, 1), (1, 1)), (10, (0, 1), (3, 1)), (11, (0, 1), (2, 1)), (12, (0, 1), (3, 1)), (13, (0, 1), (2, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide +kernel

theorem hN4 : ctx.N < 4096 := by decide +kernel

end CapsetPaper.PartII.Seven.Box7.G482q.F5

end
