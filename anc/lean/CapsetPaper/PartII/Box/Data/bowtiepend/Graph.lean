module

public import CapsetPaper.PartII.Box.Data.bowtiepend.F0_All
public import CapsetPaper.PartII.Box.Data.bowtiepend.F1_All
public import CapsetPaper.PartII.Box.Data.bowtiepend.F2_All
public import CapsetPaper.PartII.Box.Data.bowtiepend.F3_All
public import CapsetPaper.PartII.Box.Data.bowtiepend.F4_All
public import CapsetPaper.PartII.Box.Data.bowtiepend.F5_All

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.bowtiepend

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census

def reps : List (ℕ × ℕ) := [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3)]

def orbitList : List (ℕ × List ℕ) := [(0, [0, 1, 2, 3, 4, 5]), (0, []), (0, []), (1, [0, 1, 2, 3, 4, 5]), (2, [0, 1, 2, 3, 4, 5]), (3, [0, 1, 2, 3, 4, 5]), (3, [0, 1, 3, 2, 4, 5]), (4, [0, 1, 2, 3, 4, 5]), (0, []), (5, [0, 1, 2, 3, 4, 5]), (0, []), (0, []), (0, []), (0, []), (0, [])]

def orbit (k : ℕ) : ℕ × List ℕ := orbitList.getD k (0, [])

theorem orbit_ok : orbitOK 6 adj reps orbit = true := by decide +kernel

theorem hfiles : ∀ j < reps.length, ∀ d : Fin 6 → Fin 6 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 6, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
      d a b = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) → edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by
  intro j hj
  match j, hj with
  | 0, _ => exact CapsetPaper.PartII.Box.Data.bowtiepend.F0.file_ok
  | 1, _ => exact CapsetPaper.PartII.Box.Data.bowtiepend.F1.file_ok
  | 2, _ => exact CapsetPaper.PartII.Box.Data.bowtiepend.F2.file_ok
  | 3, _ => exact CapsetPaper.PartII.Box.Data.bowtiepend.F3.file_ok
  | 4, _ => exact CapsetPaper.PartII.Box.Data.bowtiepend.F4.file_ok
  | 5, _ => exact CapsetPaper.PartII.Box.Data.bowtiepend.F5.file_ok
  | _ + 6, h => exact absurd h (by simp [reps])

/-- `∑_E d ≤ L C(d)` for every Ptolemaic pseudometric on `bowtiepend` (box certificates). -/
theorem ptolemaic_bound : ∀ d : Fin 6 → Fin 6 → ℝ, IsPseudometric d → IsPtolemaic d →
    edgeSum Gr d ≤ (Lc : ℝ) * Cq d :=
  graph_bound_of_files Gr adj hG Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok

end CapsetPaper.PartII.Box.Data.bowtiepend

end
