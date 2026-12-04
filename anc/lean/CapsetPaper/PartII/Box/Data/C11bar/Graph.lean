module

public import CapsetPaper.PartII.Box.Data.C11bar.F0_All
public import CapsetPaper.PartII.Box.Data.C11bar.F1_All
public import CapsetPaper.PartII.Box.Data.C11bar.F2_All
public import CapsetPaper.PartII.Box.Data.C11bar.F3_All

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.C11bar

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census

def reps : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5)]

def orbitList : List (ℕ × List ℕ) := [(0, []), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (3, [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]), (2, [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]), (1, [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]), (0, [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]), (0, []), (0, []), (0, [3, 2, 1, 0, 10, 9, 8, 7, 6, 5, 4]), (1, [4, 3, 2, 1, 0, 10, 9, 8, 7, 6, 5]), (2, [5, 4, 3, 2, 1, 0, 10, 9, 8, 7, 6]), (3, [6, 5, 4, 3, 2, 1, 0, 10, 9, 8, 7]), (3, [1, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2]), (2, [1, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2]), (1, [1, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2]), (0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]), (0, []), (0, [4, 3, 2, 1, 0, 10, 9, 8, 7, 6, 5]), (1, [5, 4, 3, 2, 1, 0, 10, 9, 8, 7, 6]), (2, [6, 5, 4, 3, 2, 1, 0, 10, 9, 8, 7]), (3, [7, 6, 5, 4, 3, 2, 1, 0, 10, 9, 8]), (3, [2, 1, 0, 10, 9, 8, 7, 6, 5, 4, 3]), (2, [2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1]), (1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]), (0, []), (0, [5, 4, 3, 2, 1, 0, 10, 9, 8, 7, 6]), (1, [6, 5, 4, 3, 2, 1, 0, 10, 9, 8, 7]), (2, [7, 6, 5, 4, 3, 2, 1, 0, 10, 9, 8]), (3, [8, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7]), (3, [2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1]), (2, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]), (0, []), (0, [6, 5, 4, 3, 2, 1, 0, 10, 9, 8, 7]), (1, [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6]), (2, [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6]), (3, [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6]), (3, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]), (0, []), (0, [6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5]), (1, [6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5]), (2, [6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5]), (3, [6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5]), (0, []), (0, [5, 6, 7, 8, 9, 10, 0, 1, 2, 3, 4]), (1, [5, 6, 7, 8, 9, 10, 0, 1, 2, 3, 4]), (2, [5, 6, 7, 8, 9, 10, 0, 1, 2, 3, 4]), (0, []), (0, [4, 5, 6, 7, 8, 9, 10, 0, 1, 2, 3]), (1, [4, 5, 6, 7, 8, 9, 10, 0, 1, 2, 3]), (0, []), (0, [3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2]), (0, [])]

def orbit (k : ℕ) : ℕ × List ℕ := orbitList.getD k (0, [])

theorem orbit_ok : orbitOK 11 adj reps orbit = true := by decide +kernel

theorem hfiles : ∀ j < reps.length, ∀ d : Fin 11 → Fin 11 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 11, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
      d a b = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) → edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by
  intro j hj
  match j, hj with
  | 0, _ => exact CapsetPaper.PartII.Box.Data.C11bar.F0.file_ok
  | 1, _ => exact CapsetPaper.PartII.Box.Data.C11bar.F1.file_ok
  | 2, _ => exact CapsetPaper.PartII.Box.Data.C11bar.F2.file_ok
  | 3, _ => exact CapsetPaper.PartII.Box.Data.C11bar.F3.file_ok
  | _ + 4, h => exact absurd h (by simp [reps])

/-- `∑_E d ≤ L C(d)` for every Ptolemaic pseudometric on `C11bar` (box certificates). -/
theorem ptolemaic_bound : ∀ d : Fin 11 → Fin 11 → ℝ, IsPseudometric d → IsPtolemaic d →
    edgeSum Gr d ≤ (Lc : ℝ) * Cq d :=
  graph_bound_of_files Gr adj hG Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok

end CapsetPaper.PartII.Box.Data.C11bar

end
