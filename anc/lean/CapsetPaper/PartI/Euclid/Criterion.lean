module

public import CapsetPaper.PartI.Euclid.Generic
public import CapsetPaper.PartI.Euclid.Dist
public import CapsetPaper.Metric.Proof.Hull

/-!
# Realizing a spectral point in a Hadamard spectral space

Paper (proof of Corollary 3.3): "Let `F` be a spectral point on three parties.  It is a spectral
space on at most three points with `δ = 1`.  By (H5) and (H6) this space embeds, with prices,
into a Hadamard spectral space `Y`, in which three sites `xᵢ` realize `F`."  The frozen statement
`Cor3_3` is proved by `CapsetPaper.PartI.cor3_3` (`PartI/Proof/Cor3_3.lean`).

* `realize_spectralPoint` — (H1)'s quotient clause, (H5)'s embedding into a complete uniquely
  geodesic spectral space, (H6) (CAT(0));
* `logb_le_mul_logb` — `log r ≤ w log D` from `r ≤ D^w` (also for `r = 0`).
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor CapsetPaper.Geom Set

universe u

variable {k : Type u} [Field k]

/-- Every spectral point on three parties is realized by three sites of a Hadamard spectral
space ((H1) quotient, (H5) embedding, (H6)). -/
theorem realize_spectralPoint (hcalc : H_calc k) (hgeod : H_geod k) (hcat : H_cat k)
    (F : SpectralPoint k (Fin 3)) :
    ∃ (Z : Type) (_ : MetricSpace Z) (PZ : SpectralSpace k Z) (x : Fin 3 → Z),
      IsHadamard Z ∧ PZ.Realizes x F := by
  obtain ⟨Q, _, PQ, π, -, -, hπp⟩ := hcalc.2.2.2 (Fin 3) F
  obtain ⟨Z, _, PZ, e, hZc, hZug, -, hePrice⟩ := hgeod.1 Q PQ
  have hZcat : IsCAT0 Z := hcat Z ⟨PZ⟩ hZc hZug.1
  refine ⟨Z, inferInstance, PZ, fun i => e (π i), ⟨hZcat, hZc⟩, ?_, fun T hT => ?_⟩
  · have h1 := hePrice (Fin 3) (unit 2) (unit_two_nonzero (Fin 3)) π
    have h2 := hπp (Fin 3) (unit 2) (unit_two_nonzero (Fin 3)) id
    rw [show π ∘ id = π from rfl] at h2
    show PZ.price (unit 2) (e ∘ π) = 1
    rw [h1, h2, SpectralPoint.priceAt, SpectralPoint.price, spectralPoint_group_id]
    have h3 : (F (unit 2) : ℝ) = 2 := by
      have := F.map_unit' 2
      exact_mod_cast this
    rw [h3, Real.logb_self_eq_one one_lt_two]
  · have h1 := hePrice (Fin 3) T hT π
    have h2 := hπp (Fin 3) T hT id
    rw [show π ∘ id = π from rfl] at h2
    show Real.logb 2 (F T : ℝ) = PZ.price T (e ∘ π)
    rw [h1, h2, SpectralPoint.priceAt, SpectralPoint.price, spectralPoint_group_id]

/-- `log rᵢ ≤ wᵢ log D` when `rᵢ ≤ D^{wᵢ}`, `D ≥ 1`, `wᵢ ≥ 0` (also for `rᵢ = 0`). -/
theorem logb_le_mul_logb {r D w : ℝ} (hr : 0 ≤ r) (hD : 1 ≤ D) (hw : 0 ≤ w) (h : r ≤ D ^ w) :
    Real.logb 2 r ≤ w * Real.logb 2 D := by
  rcases hr.lt_or_eq with hr | hr
  · calc Real.logb 2 r ≤ Real.logb 2 (D ^ w) :=
          Real.logb_le_logb_of_le (by norm_num) hr h
      _ = w * Real.logb 2 D := Real.logb_rpow_eq_mul_logb_of_pos (by linarith)
  · rw [← hr, Real.logb_zero]
    exact mul_nonneg hw (Real.logb_nonneg (by norm_num) hD)

end CapsetPaper.PartI.Euclid

end
