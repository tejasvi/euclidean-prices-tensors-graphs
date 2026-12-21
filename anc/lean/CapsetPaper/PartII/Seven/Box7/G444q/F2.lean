module

public import CapsetPaper.PartII.Seven.Box7.G444q.Base

/-! `G7.444q_F13_e13_edge.jsonl.xz` (8 leaves). -/

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G444q.F2

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G444q

def ctx : Ctx where
  n := 6
  adj := adj
  ke := 6
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(0, (0, 1), (2, 1)), (2, (0, 1), (2, 1)), (5, (0, 1), (3, 1)), (7, (0, 1), (1, 1)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))]

def tree : BTree := (.node 2 (1, 1) (.node 5 (1, 1) (.node 7 (3, 5) (.leaf 0) (.leaf 1)) (.node 7 (3, 5) (.leaf 2) (.leaf 3))) (.node 5 (1, 1) (.node 7 (3, 5) (.leaf 4) (.leaf 5)) (.node 7 (3, 5) (.leaf 6) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(0, (0, 1), (2, 1)), (2, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (7, (0, 1), (3, 5)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (2, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (7, (3, 5), (1, 1)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (2, (0, 1), (1, 1)), (5, (1, 1), (3, 1)), (7, (0, 1), (3, 5)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (2, (0, 1), (1, 1)), (5, (1, 1), (3, 1)), (7, (3, 5), (1, 1)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (2, (1, 1), (2, 1)), (5, (0, 1), (1, 1)), (7, (0, 1), (3, 5)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (2, (1, 1), (2, 1)), (5, (0, 1), (1, 1)), (7, (3, 5), (1, 1)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (2, (1, 1), (2, 1)), (5, (1, 1), (3, 1)), (7, (0, 1), (3, 5)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (2, (1, 1), (2, 1)), (5, (1, 1), (3, 1)), (7, (3, 5), (1, 1)), (8, (0, 1), (1, 1)), (9, (0, 1), (3, 1)), (12, (0, 1), (1, 1)), (13, (0, 1), (1, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide +kernel

theorem hN4 : ctx.N < 4096 := by decide +kernel

end CapsetPaper.PartII.Seven.Box7.G444q.F2

end
