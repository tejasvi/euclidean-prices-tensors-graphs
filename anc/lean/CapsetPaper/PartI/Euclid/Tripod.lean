module

public import CapsetPaper.PartI.Euclid.Dist
public import CapsetPaper.PartI.Euclid.Charts

/-!
# Lemma 5.2, first part: preliminaries

* Gromov arms `αᵢ = (p_{i+1} | p_{i+2})_{pᵢ}` are nonnegative with `d(pᵢ, pⱼ) = αᵢ + αⱼ`.
* `CapsetPaper.Dstar` is positively homogeneous.
* Degenerate configurations (two sites coincide): `D*(α) = max dᵢⱼ ≤ δ` by Lemma 5.1.
* Scalar extension of the tensors used: `Δ_P(q)`, `⟨r⟩` and groupings commute with `Tensor.map`.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor

universe u

/-- The Gromov arms of three points. -/
noncomputable def gromovArms {Y : Type} [MetricSpace Y] (p : Fin 3 → Y) : Fin 3 → ℝ :=
  fun i => Metric.gromovProduct (p i) (p (i + 1)) (p (i + 2))

theorem gromovArms_nonneg {Y : Type} [MetricSpace Y] (p : Fin 3 → Y) (i : Fin 3) :
    0 ≤ gromovArms p i := Metric.gromovProduct_nonneg _ _ _

theorem gromovArms_add {Y : Type} [MetricSpace Y] (p : Fin 3 → Y) (i j : Fin 3) (hij : i ≠ j) :
    dist (p i) (p j) = gromovArms p i + gromovArms p j := by
  have g0 : gromovArms p 0 = (dist (p 0) (p 1) + dist (p 0) (p 2) - dist (p 1) (p 2)) / 2 := by
    rw [gromovArms, Metric.gromovProduct_eq]; rfl
  have g1 : gromovArms p 1 = (dist (p 1) (p 2) + dist (p 1) (p 0) - dist (p 2) (p 0)) / 2 := by
    rw [gromovArms, Metric.gromovProduct_eq]; rfl
  have g2 : gromovArms p 2 = (dist (p 2) (p 0) + dist (p 2) (p 1) - dist (p 0) (p 1)) / 2 := by
    rw [gromovArms, Metric.gromovProduct_eq]; rfl
  have e10 := dist_comm (p 1) (p 0)
  have e20 := dist_comm (p 2) (p 0)
  have e21 := dist_comm (p 2) (p 1)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
  all_goals first | exact absurd rfl hij | (rw [g0, g1]; linarith) | (rw [g0, g2]; linarith) |
    (rw [g1, g0]; linarith) | (rw [g1, g2]; linarith) | (rw [g2, g0]; linarith) |
    (rw [g2, g1]; linarith)

theorem dstar_smul {t : ℝ} (ht : 0 < t) (α : Fin 3 → ℝ) :
    CapsetPaper.Dstar (fun i => t * α i) = t * CapsetPaper.Dstar α := by
  unfold CapsetPaper.Dstar
  have ht0 : t ≠ 0 := ht.ne'
  by_cases h : α 0 = 0 ∨ α 1 = 0 ∨ α 2 = 0
  · have h' : t * α 0 = 0 ∨ t * α 1 = 0 ∨ t * α 2 = 0 := by
      rcases h with h | h | h <;> simp [h]
    rw [ite_eq_left h, ite_eq_left h']; ring
  · have h' : ¬ (t * α 0 = 0 ∨ t * α 1 = 0 ∨ t * α 2 = 0) := by
      simpa [ht0] using h
    rw [ite_eq_right h, ite_eq_right h']
    push Not at h
    obtain ⟨h0, h1, h2⟩ := h
    field_simp

/-- If two of the three points coincide, `D*(α) ≤ δ` (Lemma 5.1). -/
theorem dstar_le_delta3_of_eq {k : Type u} [Field k] {Y : Type} [MetricSpace Y]
    (P : SpectralSpace k Y) (p : Fin 3 → Y) (i j : Fin 3) (hij : i ≠ j) (heq : p i = p j) :
    CapsetPaper.Dstar (gromovArms p) ≤ δ3 P p := by
  -- the arms at the two coinciding points vanish
  have hd := gromovArms_add p i j hij
  rw [heq, dist_self] at hd
  have hi0 : gromovArms p i = 0 := le_antisymm (by linarith [gromovArms_nonneg p j])
    (gromovArms_nonneg p i)
  have hzero : gromovArms p 0 = 0 ∨ gromovArms p 1 = 0 ∨ gromovArms p 2 = 0 := by
    fin_cases i
    · exact Or.inl hi0
    · exact Or.inr (Or.inl hi0)
    · exact Or.inr (Or.inr hi0)
  have hD : CapsetPaper.Dstar (gromovArms p) = gromovArms p 0 + gromovArms p 1 + gromovArms p 2 := by
    unfold CapsetPaper.Dstar; rw [ite_eq_left hzero, sub_zero]
  rw [hD]
  -- the sum of the arms is a distance
  have h01 := gromovArms_add p 0 1 (by decide)
  have h02 := gromovArms_add p 0 2 (by decide)
  have h12 := gromovArms_add p 1 2 (by decide)
  rcases hzero with h | h | h
  · have := dist_le_delta3 P p 1 2; linarith
  · have := dist_le_delta3 P p 0 2; linarith
  · have := dist_le_delta3 P p 0 1; linarith

/-! ### Scalar extension of the tensors used -/

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem map_diag {J : Type} [Fintype J] (P : J → Prop) [DecidablePred P] (q : ℕ) :
    (diag P q : Tensor k J).map (algebraMap k K) = diag P q := by
  unfold diag Tensor.map
  congr 1
  funext i
  simp only [map_sum, map_prod]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem map_unit {J : Type} [Fintype J] (r : ℕ) :
    (unit r : Tensor k J).map (algebraMap k K) = unit r := by
  unfold unit Tensor.map
  congr 1
  funext i
  simp only [map_sum, map_prod]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem map_group {ι J : Type} [Fintype ι] [DecidableEq ι] [DecidableEq J] (T : Tensor k ι)
    (x : ι → J) : (T.group x).map (algebraMap k K) = (T.map (algebraMap k K)).group x := rfl

end CapsetPaper.PartI.Euclid

end
