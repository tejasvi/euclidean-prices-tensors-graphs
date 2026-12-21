module

public import CapsetPaper.PartII.Seven.Box7.G145q.F0_All
public import CapsetPaper.PartII.Seven.Box7.G145q.F1_All
public import CapsetPaper.PartII.Seven.Box7.G145q.F2_All
public import CapsetPaper.PartII.Seven.Box7.G145q.F3_All
public import CapsetPaper.PartII.Seven.Box7.G145q.F4_All

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G145q

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox

def reps : List (ℕ × ℕ) := [(0, 2), (0, 4), (1, 4), (2, 3), (2, 4)]

def orbitList : List (ℕ × List ℕ) := [(0, []), (0, [0, 1, 2, 3, 4]), (0, [0, 1, 3, 2, 4]), (1, [0, 1, 2, 3, 4]), (0, []), (0, []), (2, [0, 1, 2, 3, 4]), (3, [0, 1, 2, 3, 4]), (4, [0, 1, 2, 3, 4]), (4, [0, 1, 3, 2, 4])]

def orbit (k : ℕ) : ℕ × List ℕ := orbitList.getD k (0, [])

theorem orbit_ok : orbitOK 5 adj reps orbit = true := by decide +kernel

theorem wt_ok : ∀ u v : Fin 5, u < v → adj u v = true → wtOK 5 adj wp (orbit (pix 5 u v)).2 = true := by
  decide +kernel

theorem hfiles : ∀ j < reps.length, ∀ d : Fin 5 → Fin 5 → ℝ, CatRows d →
    ∀ a b : Fin 5, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
      d a b = 1 → (∀ u v, Q.Adj u v → d u v ≤ 1) → wedge 5 adj wp d ≤ (Lc : ℝ) * Cq d := by
  intro j hj
  match j, hj with
  | 0, _ => exact CapsetPaper.PartII.Seven.Box7.G145q.F0.file_ok
  | 1, _ => exact CapsetPaper.PartII.Seven.Box7.G145q.F1.file_ok
  | 2, _ => exact CapsetPaper.PartII.Seven.Box7.G145q.F2.file_ok
  | 3, _ => exact CapsetPaper.PartII.Seven.Box7.G145q.F3.file_ok
  | 4, _ => exact CapsetPaper.PartII.Seven.Box7.G145q.F4.file_ok
  | _ + 5, h => exact absurd h (by simp [reps])

theorem quotient_bound : ∀ d : Fin 5 → Fin 5 → ℝ, CatRows d →
    wedge 5 adj wp d ≤ (Lc : ℝ) * Cq d :=
  wgraphC_bound_of_files Q adj hG wp Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok wt_ok

/-- Sections of the quotient map `Fin 7 → Fin 5` (one vertex of `G7.145` in each class). -/
def sections : List (List ℕ) := [[0, 2, 4, 5, 6], [0, 3, 4, 5, 6], [1, 2, 4, 5, 6], [1, 3, 4, 5, 6]]

theorem lift_ok : liftOK 7 5 (by norm_num) (g7 145) adj wp sections = true := by decide +kernel

theorem lifted_bound : ∀ d : Fin 7 → Fin 7 → ℝ, IsCAT0Config d →
    edgeSum (g7 145) d ≤ (Lc : ℝ) * Cq d :=
  cat_twin_lift (m := 5) (by norm_num) (g7 145) adj wp sections (by decide) lift_ok Lc
    quotient_bound (by norm_num [Lc])

/-- A map attaining `Lc` on `G7.k` (so `Lc ≤ L(G7.k)`). -/
def colCert : IdCert 7 := ⟨[(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], (49/6), [], [], [], [0, 0, 0, 0, 1, 2, 1]⟩

theorem colCert_ok : ColOK colCert = true ∧ colCert.edges = g7E 145 := by decide +kernel

/-- **Theorem 8.34 (ii)** for `G7.145` (weighted false-twin quotient `G7.145q`). -/
theorem bound {d : Fin 7 → Fin 7 → ℝ} (hdc : IsCAT0Config d) :
    edgeSum (g7 145) d ≤ L (g7 145) * Cq d := by
  have hd := isPseudometric_of_config hdc
  have h1 := lifted_bound d hdc
  have h2 := L_ge_of_colOK colCert colCert_ok.1
  rw [colCert_ok.2] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Cq_nonneg hd.nonneg))

end CapsetPaper.PartII.Seven.Box7.G145q

end
