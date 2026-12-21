module

public import CapsetPaper.PartII.Seven.Box7.G113q.F0_All
public import CapsetPaper.PartII.Seven.Box7.G113q.F1_All
public import CapsetPaper.PartII.Seven.Box7.G113q.F2_All
public import CapsetPaper.PartII.Seven.Box7.G113q.F3_All
public import CapsetPaper.PartII.Seven.Box7.G113q.F4_All
public import CapsetPaper.PartII.Seven.Box7.G113q.F5_All
public import CapsetPaper.PartII.Seven.Box7.G113q.F6_All

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G113q

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox

def reps : List (ℕ × ℕ) := [(0, 3), (0, 5), (1, 4), (1, 5), (2, 4), (3, 5), (4, 5)]

def orbitList : List (ℕ × List ℕ) := [(0, []), (0, []), (0, [0, 1, 2, 3, 4, 5]), (0, []), (1, [0, 1, 2, 3, 4, 5]), (0, []), (0, []), (2, [0, 1, 2, 3, 4, 5]), (3, [0, 1, 2, 3, 4, 5]), (0, []), (4, [0, 1, 2, 3, 4, 5]), (0, []), (0, []), (5, [0, 1, 2, 3, 4, 5]), (6, [0, 1, 2, 3, 4, 5])]

def orbit (k : ℕ) : ℕ × List ℕ := orbitList.getD k (0, [])

theorem orbit_ok : orbitOK 6 adj reps orbit = true := by decide +kernel

theorem wt_ok : ∀ u v : Fin 6, u < v → adj u v = true → wtOK 6 adj wp (orbit (pix 6 u v)).2 = true := by
  decide +kernel

theorem hfiles : ∀ j < reps.length, ∀ d : Fin 6 → Fin 6 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 6, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
      d a b = 1 → (∀ u v, Q.Adj u v → d u v ≤ 1) → wedge 6 adj wp d ≤ (Lc : ℝ) * Cq d := by
  intro j hj
  match j, hj with
  | 0, _ => exact CapsetPaper.PartII.Seven.Box7.G113q.F0.file_ok
  | 1, _ => exact CapsetPaper.PartII.Seven.Box7.G113q.F1.file_ok
  | 2, _ => exact CapsetPaper.PartII.Seven.Box7.G113q.F2.file_ok
  | 3, _ => exact CapsetPaper.PartII.Seven.Box7.G113q.F3.file_ok
  | 4, _ => exact CapsetPaper.PartII.Seven.Box7.G113q.F4.file_ok
  | 5, _ => exact CapsetPaper.PartII.Seven.Box7.G113q.F5.file_ok
  | 6, _ => exact CapsetPaper.PartII.Seven.Box7.G113q.F6.file_ok
  | _ + 7, h => exact absurd h (by simp [reps])

theorem quotient_bound : ∀ d : Fin 6 → Fin 6 → ℝ, IsPseudometric d → IsPtolemaic d →
    wedge 6 adj wp d ≤ (Lc : ℝ) * Cq d :=
  wgraph_bound_of_files Q adj hG wp Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok wt_ok

/-- Sections of the quotient map `Fin 7 → Fin 6` (one vertex of `G7.113` in each class). -/
def sections : List (List ℕ) := [[0, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6]]

theorem lift_ok : liftOK 7 6 (by norm_num) (g7 113) adj wp sections = true := by decide +kernel

theorem lifted_bound : ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →
    edgeSum (g7 113) d ≤ (Lc : ℝ) * Cq d := by
  intro d hd hpt
  exact twin_lift (m := 6) (by norm_num) (g7 113) adj wp sections (by decide) lift_ok Lc
    (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun d => IsPseudometric d ∧ IsPtolemaic d)
    (fun d h => h.1) (fun d h f => ⟨h.1.comp f, h.2.comp f⟩)
    (fun d h => quotient_bound d h.1 h.2) (by norm_num [Lc]) d ⟨hd, hpt⟩

/-- A map attaining `Lc` on `G7.k` (so `Lc ≤ L(G7.k)`). -/
def colCert : IdCert 7 := ⟨[(0, 4), (0, 6), (1, 4), (1, 6), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)], (169/24), [], [], [], [0, 0, 0, 0, 1, 1, 2]⟩

theorem colCert_ok : ColOK colCert = true ∧ colCert.edges = g7E 113 := by decide +kernel

/-- **Theorem 8.34 (ii)** for `G7.113` (weighted false-twin quotient `G7.113q`). -/
theorem bound {d : Fin 7 → Fin 7 → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d) :
    edgeSum (g7 113) d ≤ L (g7 113) * Cq d := by
  have h1 := lifted_bound d hd hpt
  have h2 := L_ge_of_colOK colCert colCert_ok.1
  rw [colCert_ok.2] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Cq_nonneg hd.nonneg))

end CapsetPaper.PartII.Seven.Box7.G113q

end
