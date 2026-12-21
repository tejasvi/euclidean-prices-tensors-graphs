module

public import CapsetPaper.PartII.Seven.Box7.G30q.Base

/-! `G7.30q_F03_e03_edge.jsonl.xz` (8 leaves). -/

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G30q.F0

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G30q

def ctx : Ctx where
  n := 6
  adj := adj
  ke := 2
  L := Lc

def root : List (ℕ × ℚ × ℚ) := boxv [(0, (0, 1), (2, 1)), (1, (0, 1), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (0, 1), (2, 1)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))]

def tree : BTree := (.node 0 (6, 11) (.node 1 (1, 1) (.node 6 (6, 11) (.leaf 0) (.leaf 1)) (.node 6 (6, 11) (.leaf 2) (.leaf 3))) (.node 1 (1, 1) (.node 6 (6, 11) (.leaf 4) (.leaf 5)) (.node 6 (6, 11) (.leaf 6) (.leaf 7))))

def boxes : List (List (ℕ × QQ × QQ)) := [[(0, (0, 1), (6, 11)), (1, (0, 1), (1, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (0, 1), (6, 11)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (6, 11)), (1, (0, 1), (1, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (6, 11), (2, 1)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (6, 11)), (1, (1, 1), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (0, 1), (6, 11)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))],
  [(0, (0, 1), (6, 11)), (1, (1, 1), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (6, 11), (2, 1)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))],
  [(0, (6, 11), (2, 1)), (1, (0, 1), (1, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (0, 1), (6, 11)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))],
  [(0, (6, 11), (2, 1)), (1, (0, 1), (1, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (6, 11), (2, 1)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))],
  [(0, (6, 11), (2, 1)), (1, (1, 1), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (0, 1), (6, 11)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))],
  [(0, (6, 11), (2, 1)), (1, (1, 1), (2, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (6, (6, 11), (2, 1)), (9, (0, 1), (2, 1)), (12, (0, 1), (2, 1)), (13, (0, 1), (1, 1))]]

def numLeaves : ℕ := 8

theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hN : ctx.N = (pairsList ctx.n).length := by decide +kernel

theorem hN4 : ctx.N < 4096 := by decide +kernel

end CapsetPaper.PartII.Seven.Box7.G30q.F0

end
