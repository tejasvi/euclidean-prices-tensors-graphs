module

public import CapsetPaper.Spectral.MeanWidth
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The mean width of three points of the plane

`meanWidthThreePoints_proof : CapsetPaper.MeanWidthThreePoints`: for `x₀, x₁, x₂ ∈ ℝ²`,
`W({x₀, x₁, x₂}) = √(2π) E max_i ⟪G, xᵢ⟫ = ½ (|x₀x₁| + |x₁x₂| + |x₀x₂|)`.

Proof: `G` and `-G` have the same law, so `E max = ½ E (max - min)`; pointwise
`max - min = ½ ∑_{i<j} |aᵢ - aⱼ|`; and `E |⟪a, G⟫| = ‖a‖ √(2/π)` (the law of `⟪a, G⟫` is
`N(0, ‖a‖²)`, and `∫ |x| dN(0, v) = √(2v/π)`).
-/

@[expose] public section

namespace CapsetPaper.Geom

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

/-- `∫_{(0,∞)} r e^{-b r²} dr = 1/(2b)`. -/
theorem integral_Ioi_mul_exp_neg_mul_sq_real {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r * Real.exp (-b * r ^ 2) = 1 / (2 * b) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2))
      (x * Real.exp (-b * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-b)
      simpa using this
    have h2 := h1.exp.const_mul (-(1 / (2 * b)))
    convert h2 using 1
    field_simp
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-b * x ^ 2)) (Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq hb).integrableOn
  have hlim : Tendsto (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => b * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hb
    have h2 : Tendsto (fun x : ℝ => -b * x ^ 2) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp h1
      exact this.congr fun x => by simp [neg_mul]
    have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul (-(1 / (2 * b)))
    rw [mul_zero] at h3
    exact h3
  have hcont : ContinuousWithinAt (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2)) (Ici 0) 0 :=
    (by fun_prop : Continuous fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2)).continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp

/-- The first absolute moment of `N(0, v)`: `√(2v/π)`. -/
theorem integral_abs_gaussianReal {v : NNReal} (hv : v ≠ 0) :
    ∫ x, |x| ∂(gaussianReal 0 v) = Real.sqrt (2 * v / Real.pi) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hπ := Real.pi_pos
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  set c := (Real.sqrt (2 * Real.pi * v))⁻¹ with hc
  set g : ℝ → ℝ := fun r => c * (r * Real.exp (-(1 / (2 * v)) * r ^ 2)) with hg
  have e : (fun x : ℝ => gaussianPDFReal 0 v x * |x|) = fun x => g |x| := by
    funext x
    simp only [gaussianPDFReal, sub_zero, hg, sq_abs]
    have : Real.exp (-x ^ 2 / (2 * v)) = Real.exp (-(1 / (2 * v)) * x ^ 2) := by
      congr 1; ring
    rw [this, hc]
    ring
  rw [e, integral_comp_abs (f := g)]
  simp only [hg]
  rw [integral_const_mul,
    integral_Ioi_mul_exp_neg_mul_sq_real (by positivity : (0 : ℝ) < 1 / (2 * v))]
  have hs : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (2 * Real.pi * v) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt (by positivity)
  rw [hc]
  have lhs_eq : 2 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * (1 / (2 * (1 / (2 * v))))) =
      2 * v / Real.sqrt (2 * Real.pi * v) := by field_simp
  rw [lhs_eq]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- `E |⟪a, G⟫| = ‖a‖ √(2/π)` for a standard Gaussian vector `G` in the plane. -/
theorem integral_abs_inner_stdGaussian (a : EuclideanSpace ℝ (Fin 2)) :
    ∫ u, |⟪a, u⟫| ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = ‖a‖ * Real.sqrt (2 / Real.pi) := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ a with hL
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L =
      gaussianReal 0 (‖a‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, hL, innerSL_apply_norm]
  have h1 : ∫ u, |⟪a, u⟫| ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      ∫ x, |x| ∂((stdGaussian (EuclideanSpace ℝ (Fin 2))).map L) := by
    rw [integral_map L.continuous.aemeasurable continuous_abs.aestronglyMeasurable]
    rfl
  rw [h1, hmap]
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hv : (‖a‖ ^ 2).toNNReal ≠ 0 := by
      intro h
      rw [Real.toNNReal_eq_zero] at h
      nlinarith
    rw [integral_abs_gaussianReal hv, Real.coe_toNNReal _ (sq_nonneg _),
      show 2 * ‖a‖ ^ 2 / Real.pi = ‖a‖ ^ 2 * (2 / Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `max - min` of three reals. -/
theorem max3_sub_min3 (a b c : ℝ) :
    max (max a b) c - min (min a b) c = (|a - b| + |b - c| + |a - c|) / 2 := by
  simp only [max_def, min_def, abs_eq_max_neg]
  split_ifs <;> linarith

/-- **The mean width of three points of the plane is half the perimeter.** -/
theorem meanWidthThreePoints_proof : MeanWidthThreePoints := by
  intro x
  set μ := stdGaussian (EuclideanSpace ℝ (Fin 2)) with hμ
  set M : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => max (max ⟪u, x 0⟫ ⟪u, x 1⟫) ⟪u, x 2⟫
    with hM
  set m : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => min (min ⟪u, x 0⟫ ⟪u, x 1⟫) ⟪u, x 2⟫
    with hm
  have hsupp : ∀ u, supportFun ({x 0, x 1, x 2} : Set (EuclideanSpace ℝ (Fin 2))) u = M u := by
    intro u
    haveI : Nonempty ({x 0, x 1, x 2} : Set (EuclideanSpace ℝ (Fin 2))) := ⟨⟨x 0, by simp⟩⟩
    have hbdd : BddAbove (range fun y : ({x 0, x 1, x 2} : Set (EuclideanSpace ℝ (Fin 2))) =>
        ⟪u, (y : EuclideanSpace ℝ (Fin 2))⟫) := by
      refine ⟨M u, ?_⟩
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    unfold supportFun
    apply le_antisymm
    · apply ciSup_le
      rintro ⟨y, hy⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    · refine max_le (max_le ?_ ?_) ?_
      · exact le_ciSup hbdd ⟨x 0, by simp⟩
      · exact le_ciSup hbdd ⟨x 1, by simp⟩
      · exact le_ciSup hbdd ⟨x 2, by simp⟩
  -- integrability
  have hnorm : Integrable (fun u : EuclideanSpace ℝ (Fin 2) => ‖u‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  have hinner : ∀ a : EuclideanSpace ℝ (Fin 2), Integrable (fun u => ⟪u, a⟫) μ := fun a =>
    (hnorm.mul_const ‖a‖).mono' (by fun_prop) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm u a)
  have hM_int : Integrable M μ := ((hinner (x 0)).sup (hinner (x 1))).sup (hinner (x 2))
  have hm_int : Integrable m μ := ((hinner (x 0)).inf (hinner (x 1))).inf (hinner (x 2))
  have habs_int : ∀ a : EuclideanSpace ℝ (Fin 2), Integrable (fun u => |⟪a, u⟫|) μ := fun a => by
    have := (hinner a).abs
    exact this.congr (Eventually.of_forall fun u => by simp only [real_inner_comm])
  have hMcont : Continuous M := by fun_prop
  -- symmetry `G ↦ -G`
  have hmapneg : μ.map (fun u => -u) = μ := by
    have := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2)))
    simpa using this
  have hsymm : ∫ u, M u ∂μ = -∫ u, m u ∂μ := by
    have h1 : ∫ u, M u ∂μ = ∫ u, M (-u) ∂μ := by
      conv_lhs => rw [← hmapneg]
      exact integral_map (by fun_prop) hMcont.aestronglyMeasurable
    rw [h1, ← integral_neg]
    congr 1
    funext u
    simp only [hM, hm, inner_neg_left]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  -- `M - m` pointwise
  have hpt : ∀ u, M u - m u =
      (|⟪x 0 - x 1, u⟫| + |⟪x 1 - x 2, u⟫| + |⟪x 0 - x 2, u⟫|) / 2 := by
    intro u
    simp only [hM, hm]
    rw [max3_sub_min3, inner_sub_left, inner_sub_left, inner_sub_left, real_inner_comm u (x 0),
      real_inner_comm u (x 1), real_inner_comm u (x 2)]
  have hdiff : ∫ u, (M u - m u) ∂μ =
      (‖x 0 - x 1‖ + ‖x 1 - x 2‖ + ‖x 0 - x 2‖) * Real.sqrt (2 / Real.pi) / 2 := by
    simp_rw [hpt]
    have i12 : Integrable (fun a => |⟪x 0 - x 1, a⟫| + |⟪x 1 - x 2, a⟫|) μ :=
      (habs_int _).add (habs_int _)
    rw [integral_div, integral_add i12 (habs_int _),
      integral_add (habs_int _) (habs_int _), integral_abs_inner_stdGaussian,
      integral_abs_inner_stdGaussian, integral_abs_inner_stdGaussian]
    ring
  have hMval : ∫ u, M u ∂μ =
      (‖x 0 - x 1‖ + ‖x 1 - x 2‖ + ‖x 0 - x 2‖) * Real.sqrt (2 / Real.pi) / 4 := by
    have := integral_sub hM_int hm_int
    rw [hdiff] at this
    linarith
  unfold meanWidth halfPerim
  simp_rw [hsupp]
  rw [← hμ, hMval, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hπ := Real.pi_pos
  have hkey : Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (2 / Real.pi) = 2 ^ 2 by field_simp,
      Real.sqrt_sq (by norm_num)]
  calc Real.sqrt (2 * Real.pi) * ((‖x 0 - x 1‖ + ‖x 1 - x 2‖ + ‖x 0 - x 2‖) *
        Real.sqrt (2 / Real.pi) / 4)
      = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi)) *
          (‖x 0 - x 1‖ + ‖x 1 - x 2‖ + ‖x 0 - x 2‖) / 4 := by ring
    _ = _ := by rw [hkey]; ring

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.meanWidthThreePoints_proof
