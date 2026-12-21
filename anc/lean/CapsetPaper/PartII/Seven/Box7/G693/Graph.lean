module

public import CapsetPaper.PartII.Seven.Box7.G693.F0_All
public import CapsetPaper.PartII.Seven.Box7.G693.F1_All
public import CapsetPaper.PartII.Seven.Box7.G693.F2_All
public import CapsetPaper.PartII.Seven.Box7.G693.F3_All
public import CapsetPaper.PartII.Seven.Box7.G693.F4_All
public import CapsetPaper.PartII.Seven.Box7.G693.F5_All
public import CapsetPaper.PartII.Seven.Box7.G693.F6_All

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G693

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven

def reps : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (2, 4), (2, 5)]

def orbitList : List (ℕ × List ℕ) := [(0, []), (0, []), (0, [0, 1, 2, 3, 4, 5, 6]), (1, [0, 1, 2, 3, 4, 5, 6]), (2, [0, 1, 2, 3, 4, 5, 6]), (3, [0, 1, 2, 3, 4, 5, 6]), (0, []), (4, [0, 1, 2, 3, 4, 5, 6]), (0, []), (4, [6, 1, 4, 5, 2, 3, 0]), (0, []), (0, []), (5, [0, 1, 2, 3, 4, 5, 6]), (6, [0, 1, 2, 3, 4, 5, 6]), (1, [6, 1, 4, 5, 2, 3, 0]), (6, [6, 1, 4, 5, 2, 3, 0]), (0, []), (2, [6, 1, 4, 5, 2, 3, 0]), (0, []), (0, []), (0, [6, 1, 4, 5, 2, 3, 0])]

def orbit (k : ℕ) : ℕ × List ℕ := orbitList.getD k (0, [])

theorem orbit_ok : orbitOK 7 adj reps orbit = true := by decide +kernel

theorem hfiles : ∀ j < reps.length, ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 7, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
      d a b = 1 → (∀ u v, (g7 693).Adj u v → d u v ≤ 1) → edgeSum (g7 693) d ≤ (Lc : ℝ) * Cq d := by
  intro j hj
  match j, hj with
  | 0, _ => exact CapsetPaper.PartII.Seven.Box7.G693.F0.file_ok
  | 1, _ => exact CapsetPaper.PartII.Seven.Box7.G693.F1.file_ok
  | 2, _ => exact CapsetPaper.PartII.Seven.Box7.G693.F2.file_ok
  | 3, _ => exact CapsetPaper.PartII.Seven.Box7.G693.F3.file_ok
  | 4, _ => exact CapsetPaper.PartII.Seven.Box7.G693.F4.file_ok
  | 5, _ => exact CapsetPaper.PartII.Seven.Box7.G693.F5.file_ok
  | 6, _ => exact CapsetPaper.PartII.Seven.Box7.G693.F6.file_ok
  | _ + 7, h => exact absurd h (by simp [reps])

theorem ptolemaic_bound : ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →
    edgeSum (g7 693) d ≤ (Lc : ℝ) * Cq d :=
  graph_bound_of_files (g7 693) adj hG Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok

/-- A map attaining `Lc` (so `Lc ≤ L(G7.k)`). -/
def colCert : IdCert 7 := ⟨[(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (5, 6)], (2209/240), [], [], [], [0, 0, 0, 1, 2, 1, 2]⟩

theorem colCert_ok : ColOK colCert = true ∧ colCert.edges = g7E 693 := by decide +kernel

/-- **Theorem 8.34 (ii)** for `G7.693`: every Ptolemaic pseudometric satisfies `∑_E d ≤ L(G) C(d)`. -/
theorem bound {d : Fin 7 → Fin 7 → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d) :
    edgeSum (g7 693) d ≤ L (g7 693) * Cq d := by
  have h1 := ptolemaic_bound d hd hpt
  have h2 := L_ge_of_colOK colCert colCert_ok.1
  rw [colCert_ok.2] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Cq_nonneg hd.nonneg))

end CapsetPaper.PartII.Seven.Box7.G693

end
