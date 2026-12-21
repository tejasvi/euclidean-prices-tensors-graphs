module

public import CapsetPaper.PartII.Seven.Box7.G65q.Base

/-! `G7.65q_F04_e04_edge.jsonl.xz` (8 leaves). -/

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G65q.F1

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G65q

def ctx : Ctx where
  n := 5
  adj := adj
  ke := 3
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(0, (0, 1), (2, 1)), (1, (0, 1), (1, 1)), (2, (0, 1), (2, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (1, 1)), (9, (0, 1), (1, 1))]

def tree : BTree := (.node 1 (7, 13) (.node 2 (1, 1) (.node 8 (7, 13) (.leaf 0) (.leaf 1)) (.node 8 (7, 13) (.leaf 2) (.leaf 3))) (.node 2 (1, 1) (.node 8 (7, 13) (.leaf 4) (.leaf 5)) (.node 8 (7, 13) (.leaf 6) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(0, (0, 1), (2, 1)), (1, (0, 1), (7, 13)), (2, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (7, 13)), (9, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (1, (0, 1), (7, 13)), (2, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (8, (7, 13), (1, 1)), (9, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (1, (0, 1), (7, 13)), (2, (1, 1), (2, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (7, 13)), (9, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (1, (0, 1), (7, 13)), (2, (1, 1), (2, 1)), (6, (0, 1), (1, 1)), (8, (7, 13), (1, 1)), (9, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (1, (7, 13), (1, 1)), (2, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (7, 13)), (9, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (1, (7, 13), (1, 1)), (2, (0, 1), (1, 1)), (6, (0, 1), (1, 1)), (8, (7, 13), (1, 1)), (9, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (1, (7, 13), (1, 1)), (2, (1, 1), (2, 1)), (6, (0, 1), (1, 1)), (8, (0, 1), (7, 13)), (9, (0, 1), (1, 1))],
  [(0, (0, 1), (2, 1)), (1, (7, 13), (1, 1)), (2, (1, 1), (2, 1)), (6, (0, 1), (1, 1)), (8, (7, 13), (1, 1)), (9, (0, 1), (1, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide +kernel

theorem hN4 : ctx.N < 4096 := by decide +kernel

end CapsetPaper.PartII.Seven.Box7.G65q.F1

end
