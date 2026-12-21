module

public import CapsetPaper.PartII.Seven.Box7.G65q.Base

/-! `G7.65q_F34_e34_edge.jsonl.xz` (8 leaves). -/

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G65q.F4

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G65q

def ctx : Ctx where
  n := 5
  adj := adj
  ke := 9
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(2, (0, 1), (2, 1)), (3, (0, 1), (1, 1)), (5, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))]

def tree : BTree := (.node 2 (1, 1) (.node 3 (1, 2) (.node 5 (1, 2) (.leaf 0) (.leaf 1)) (.node 5 (1, 2) (.leaf 2) (.leaf 3))) (.node 3 (1, 2) (.node 5 (1, 2) (.leaf 4) (.leaf 5)) (.node 5 (1, 2) (.leaf 6) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(2, (0, 1), (1, 1)), (3, (0, 1), (1, 2)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))],
  [(2, (0, 1), (1, 1)), (3, (0, 1), (1, 2)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))],
  [(2, (0, 1), (1, 1)), (3, (1, 2), (1, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))],
  [(2, (0, 1), (1, 1)), (3, (1, 2), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))],
  [(2, (1, 1), (2, 1)), (3, (0, 1), (1, 2)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))],
  [(2, (1, 1), (2, 1)), (3, (0, 1), (1, 2)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))],
  [(2, (1, 1), (2, 1)), (3, (1, 2), (1, 1)), (5, (0, 1), (1, 2)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))],
  [(2, (1, 1), (2, 1)), (3, (1, 2), (1, 1)), (5, (1, 2), (1, 1)), (6, (0, 1), (1, 1)), (7, (0, 1), (2, 1)), (8, (0, 1), (1, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide +kernel

theorem hN4 : ctx.N < 4096 := by decide +kernel

end CapsetPaper.PartII.Seven.Box7.G65q.F4

end
