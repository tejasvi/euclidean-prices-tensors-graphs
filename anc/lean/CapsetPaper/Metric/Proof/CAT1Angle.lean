module

public import CapsetPaper.Metric.Proof.ConeCAT1
public import CapsetPaper.Metric.Proof.FirstVariation
public import CapsetPaper.Metric.Proof.AngleTriangle
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angles in CAT(1) spaces are at most spherical comparison angles

`CAT1_angle_comparison_proof : CAT1_angle_comparison` [BH, II.1.7(4)].

For small `s, t`, CAT(1) comparison in the triangle `x, y, z` (comparison triangle in `S²` with
angle `γ = γ(d(x,y), d(x,z); d(y,z))` at `x̄`) gives `d(c(s), c'(t)) ≤ D(s,t)`, the spherical
distance with `cos D = cos s cos t + sin s sin t cos γ`.  The Euclidean angle with sides `s, t, D`
is `≤ γ` (`eucl_angle_le_sph`): `w ↦ cos √w` is convex on `[0, π²]` (`cos_sqrt_convexOn`; its
derivative is `-sinc(√w)/2`, and `sinc` decreases on `(0, π]`), so it lies below its chord between
`(s-t)²` and `(s+t)²`, which is `cos D ≥ cos √(s² + t² - 2st cos γ)`.  Hence every comparison
angle `∠̄_x(c(s), c'(t))` with `s, t` small is `≤ γ`, and so is their `limsup`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

/-! ### Real analysis -/

/-- `sin u / u` decreases on `(0, π]`. -/
theorem sin_div_antitoneOn : AntitoneOn (fun u : ℝ => Real.sin u / u) (Ioc 0 Real.pi) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 Real.pi)
  · exact ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id
      fun x hx => ne_of_gt hx.1
  · rw [interior_Ioc]
    intro x hx
    exact (DifferentiableAt.div Real.differentiableAt_sin differentiableAt_id
      (ne_of_gt hx.1)).differentiableWithinAt
  · rw [interior_Ioc]
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hd : HasDerivAt (fun u : ℝ => Real.sin u / u) ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    rcases lt_or_ge x (Real.pi / 2) with h | h
    · have htan := Real.le_tan hx.1.le h
      have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], h⟩
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
      linarith
    · have hcos : Real.cos x ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hx.2, Real.pi_pos])
      have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
      nlinarith [hx.1]

/-- `w ↦ cos √w` is convex on `[0, π²]`. -/
theorem cos_sqrt_convexOn : ConvexOn ℝ (Icc 0 (Real.pi ^ 2)) (fun w : ℝ => Real.cos (Real.sqrt w)) := by
  have hderiv : ∀ w : ℝ, 0 < w → HasDerivAt (fun w : ℝ => Real.cos (Real.sqrt w))
      (-Real.sin (Real.sqrt w) * (1 / (2 * Real.sqrt w))) w := fun w hw =>
    (Real.hasDerivAt_sqrt (ne_of_gt hw)).cos
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 (Real.pi ^ 2))
  · exact (Real.continuous_cos.comp Real.continuous_sqrt).continuousOn
  · rw [interior_Icc]
    intro w hw
    exact (hderiv w hw.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro w₁ hw₁ w₂ hw₂ h12
    rw [(hderiv w₁ hw₁.1).deriv, (hderiv w₂ hw₂.1).deriv]
    have hs1 : 0 < Real.sqrt w₁ := Real.sqrt_pos.2 hw₁.1
    have hs2 : 0 < Real.sqrt w₂ := Real.sqrt_pos.2 hw₂.1
    have hπ2 : Real.sqrt w₂ ≤ Real.pi := by
      rw [show Real.pi = Real.sqrt (Real.pi ^ 2) from (Real.sqrt_sq Real.pi_pos.le).symm]
      exact Real.sqrt_le_sqrt hw₂.2.le
    have hπ1 : Real.sqrt w₁ ≤ Real.pi := le_trans (Real.sqrt_le_sqrt h12) hπ2
    have hmono := sin_div_antitoneOn ⟨hs1, hπ1⟩ ⟨hs2, hπ2⟩ (Real.sqrt_le_sqrt h12)
    simp only at hmono
    have e1 : -Real.sin (Real.sqrt w₁) * (1 / (2 * Real.sqrt w₁)) =
        -(Real.sin (Real.sqrt w₁) / Real.sqrt w₁) / 2 := by field_simp
    have e2 : -Real.sin (Real.sqrt w₂) * (1 / (2 * Real.sqrt w₂)) =
        -(Real.sin (Real.sqrt w₂) / Real.sqrt w₂) / 2 := by field_simp
    rw [e1, e2]
    linarith

/-- The chord inequality: `cos √(s² + t² - 2stc) ≤ cos s cos t + c sin s sin t`. -/
theorem cos_chord {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ Real.pi) (hc1 : -1 ≤ c)
    (hc2 : c ≤ 1) :
    Real.cos (Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * c)) ≤
      Real.cos s * Real.cos t + c * (Real.sin s * Real.sin t) := by
  have hπ := Real.pi_pos
  have hx : (s - t) ^ 2 ∈ Icc (0 : ℝ) (Real.pi ^ 2) :=
    ⟨sq_nonneg _, by nlinarith [abs_le.2 (⟨by linarith, by linarith⟩ : -(s + t) ≤ s - t ∧ s - t ≤ s + t)]⟩
  have hy : (s + t) ^ 2 ∈ Icc (0 : ℝ) (Real.pi ^ 2) := ⟨sq_nonneg _, by nlinarith⟩
  have h := cos_sqrt_convexOn.2 hx hy (by linarith : (0 : ℝ) ≤ (1 + c) / 2)
    (by linarith : (0 : ℝ) ≤ (1 - c) / 2) (by ring : (1 + c) / 2 + (1 - c) / 2 = 1)
  simp only [smul_eq_mul] at h
  have e1 : (1 + c) / 2 * (s - t) ^ 2 + (1 - c) / 2 * (s + t) ^ 2 = s ^ 2 + t ^ 2 - 2 * s * t * c := by
    ring
  rw [e1, Real.sqrt_sq_eq_abs, Real.cos_abs, Real.sqrt_sq (by linarith)] at h
  rw [Real.cos_sub, Real.cos_add] at h
  linarith

/-- The Euclidean angle with sides `s, t` and third side `d ≤ D` is at most the spherical angle
`γ`, where `cos D = cos s cos t + sin s sin t cos γ` (for `s + t ≤ π`). -/
theorem eucl_angle_le_sph {s t d γ : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t ≤ Real.pi)
    (hγ0 : 0 ≤ γ) (hγπ : γ ≤ Real.pi) (hd0 : 0 ≤ d)
    (hd : d ≤ Real.arccos (Real.cos s * Real.cos t + Real.sin s * Real.sin t * Real.cos γ)) :
    Real.arccos ((s ^ 2 + t ^ 2 - d ^ 2) / (2 * s * t)) ≤ γ := by
  have hc1 := Real.neg_one_le_cos γ
  have hc2 := Real.cos_le_one γ
  have hrad : 0 ≤ s ^ 2 + t ^ 2 - 2 * s * t * Real.cos γ := by
    nlinarith [sq_nonneg (s - t), mul_nonneg (mul_nonneg hs.le ht.le) (sub_nonneg.2 hc2)]
  set dE := Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos γ) with hdE
  have hdE0 : 0 ≤ dE := Real.sqrt_nonneg _
  have hdE2 : dE ^ 2 = s ^ 2 + t ^ 2 - 2 * s * t * Real.cos γ := Real.sq_sqrt hrad
  have hdEle : dE ≤ Real.pi := by
    have : dE ≤ s + t := by
      rw [hdE]
      rw [show s + t = Real.sqrt ((s + t) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_le_sqrt
        (by nlinarith [mul_nonneg (mul_nonneg hs.le ht.le) (by linarith : (0 : ℝ) ≤ 1 + Real.cos γ)])
    linarith
  have hchord := cos_chord hs.le ht.le hst hc1 hc2
  rw [← hdE] at hchord
  have hD : Real.arccos (Real.cos s * Real.cos t + Real.sin s * Real.sin t * Real.cos γ) ≤ dE := by
    calc Real.arccos (Real.cos s * Real.cos t + Real.sin s * Real.sin t * Real.cos γ)
        ≤ Real.arccos (Real.cos dE) := Real.arccos_le_arccos (by linarith)
      _ = dE := Real.arccos_cos hdE0 hdEle
  have hdd : d ^ 2 ≤ dE ^ 2 := pow_le_pow_left₀ hd0 (hd.trans hD) 2
  have hst0 : 0 < 2 * s * t := by positivity
  have hcos : Real.cos γ ≤ (s ^ 2 + t ^ 2 - d ^ 2) / (2 * s * t) := by
    rw [le_div_iff₀ hst0]; nlinarith
  calc Real.arccos ((s ^ 2 + t ^ 2 - d ^ 2) / (2 * s * t)) ≤ Real.arccos (Real.cos γ) :=
        Real.arccos_le_arccos hcos
    _ = γ := Real.arccos_cos hγ0 hγπ

/-! ### The angle comparison -/

/-- **Angles in CAT(1) spaces are at most spherical comparison angles** [BH, II.1.7(4)]. -/
theorem CAT1_angle_comparison_proof : CAT1_angle_comparison.{u} := by
  intro X _ hX x y z hxy hxz hyz hper
  set A := dist x y with hA
  set B := dist x z with hB
  set C := dist y z with hC
  have hA0 : 0 < A := dist_pos.2 hxy
  have hB0 : 0 < B := dist_pos.2 hxz
  have hC0 : 0 < C := dist_pos.2 hyz
  have t1 : A ≤ B + C := by
    have := dist_triangle x z y; rw [dist_comm z y] at this; linarith
  have t2 : B ≤ A + C := dist_triangle x y z
  have t3 : C ≤ A + B := by
    have := dist_triangle y x z; rw [dist_comm y x] at this; linarith
  have hAπ : A < Real.pi := by linarith
  have hBπ : B < Real.pi := by linarith
  have hCπ : C < Real.pi := by linarith
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA0 hAπ
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB0 hBπ
  have hgram := sph_gram_nonneg hA0.le hAπ.le hC0.le hCπ.le hB0 hBπ
    (abs_le.2 ⟨by linarith, by linarith⟩) t3 (by linarith)
  set r := (Real.cos C - Real.cos A * Real.cos B) / (Real.sin A * Real.sin B) with hr
  have hAB : 0 < Real.sin A * Real.sin B := mul_pos hsA hsB
  have hr2 : r ^ 2 ≤ 1 := by
    rw [hr, div_pow, div_le_one (by positivity)]; exact hgram
  have hrabs : |r| ≤ 1 := (sq_le_one_iff_abs_le_one r).1 hr2
  set γ := sphCompAngle A B C with hγ
  have hcosγ : Real.cos γ = r := Real.cos_arccos (abs_le.1 hrabs).1 (abs_le.1 hrabs).2
  have hγ0 : 0 ≤ γ := Real.arccos_nonneg _
  have hγπ : γ ≤ Real.pi := Real.arccos_le_pi _
  have hCcos : Real.cos A * Real.cos B + Real.sin A * Real.sin B * Real.cos γ = Real.cos C := by
    rw [hcosγ, hr]; field_simp; ring
  -- geodesics
  have hg1 : IsGeodesicPath (geodPath x y) x y := geodPath_spec (hX.1 x y hAπ)
  have hg2 : IsGeodesicPath (geodPath x z) x z := geodPath_spec (hX.1 x z hBπ)
  obtain ⟨g3, hg3⟩ := hX.1 y z hCπ
  have hg2r := hg2.reverse
  let T : GeodesicTriangle X :=
    { vtx := ![x, y, z]
      side := ![geodPath x y, g3, fun τ => geodPath x z (dist x z - τ)]
      side_isGeodesic := by
        intro i
        fin_cases i
        · exact hg1
        · exact hg3
        · exact hg2r }
  have hlen0 : T.sideLength 0 = A := rfl
  have hlen1 : T.sideLength 1 = C := rfl
  have hlen2 : T.sideLength 2 = B := by show dist z x = B; rw [dist_comm]
  have hperT : T.perimeter < 2 * Real.pi := by
    unfold GeodesicTriangle.perimeter; rw [hlen0, hlen1, hlen2]; linarith
  -- the comparison triangle in `S²`
  have hunit : ∀ τ : ℝ, Real.cos τ ^ 2 + (Real.sin τ * Real.cos γ) ^ 2 +
      (Real.sin τ * Real.sin γ) ^ 2 = 1 := fun τ => by
    linear_combination Real.sin τ ^ 2 * Real.sin_sq_add_cos_sq γ + Real.cos_sq_add_sin_sq τ
  let zpt : ℝ → S2 := fun τ => sphPt (Real.cos τ) (Real.sin τ * Real.cos γ) (Real.sin τ * Real.sin γ)
    (hunit τ)
  let vb : Fin 3 → S2 := ![eqPt 0, eqPt A, zpt B]
  have d_eq_z : ∀ θ τ : ℝ, sphDist (eqPt θ) (zpt τ) =
      Real.arccos (Real.cos θ * Real.cos τ + Real.sin θ * Real.sin τ * Real.cos γ) := by
    intro θ τ
    unfold eqPt
    rw [sphDist_sphPt]
    congr 1; ring
  have d_z_z : ∀ τ τ' : ℝ, sphDist (zpt τ) (zpt τ') = Real.arccos (Real.cos (τ - τ')) := by
    intro τ τ'
    rw [sphDist_sphPt]
    congr 1
    rw [Real.cos_sub]
    linear_combination (Real.sin τ * Real.sin τ') * Real.sin_sq_add_cos_sq γ
  have hvb : T.IsComparisonTriangle sphDist vb := by
    intro i
    fin_cases i
    · show sphDist (eqPt 0) (eqPt A) = T.sideLength 0
      rw [hlen0, sphDist_eqPt (abs_nonneg _) (by rw [zero_sub, abs_neg, abs_of_pos hA0]; exact hAπ.le),
        zero_sub, abs_neg, abs_of_pos hA0]
    · show sphDist (eqPt A) (zpt B) = T.sideLength 1
      rw [hlen1, d_eq_z, hCcos, Real.arccos_cos hC0.le hCπ.le]
    · show sphDist (zpt B) (eqPt 0) = T.sideLength 2
      rw [hlen2, sphDist_comm, d_eq_z, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, zero_mul,
        add_zero, Real.arccos_cos hB0.le hBπ.le]
  -- the comparison inequality for points of the two sides at `x`
  have hcomp : ∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) B,
      dist (geodPath x y s) (geodPath x z t) ≤
        Real.arccos (Real.cos s * Real.cos t + Real.sin s * Real.sin t * Real.cos γ) := by
    intro s hs t ht
    have hp : T.IsComparisonPoint sphDist vb 0 s (eqPt s) := by
      refine ⟨?_, ?_⟩
      · show sphDist (eqPt 0) (eqPt s) = s
        rw [sphDist_eqPt (abs_nonneg _) (by rw [zero_sub, abs_neg, abs_of_nonneg hs.1]; linarith [hs.2]),
          zero_sub, abs_neg, abs_of_nonneg hs.1]
      · show sphDist (eqPt s) (eqPt A) = T.sideLength 0 - s
        rw [hlen0, sphDist_eqPt (abs_nonneg _)
          (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]),
          abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
    have hq : T.IsComparisonPoint sphDist vb 2 (B - t) (zpt t) := by
      refine ⟨?_, ?_⟩
      · show sphDist (zpt B) (zpt t) = B - t
        rw [d_z_z, Real.arccos_cos (by linarith [ht.2]) (by linarith [ht.1])]
      · show sphDist (zpt t) (eqPt 0) = T.sideLength 2 - (B - t)
        rw [hlen2, sphDist_comm, d_eq_z, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, zero_mul,
          add_zero, Real.arccos_cos ht.1 (by linarith [ht.2])]
        ring
    have key := hX.2 T hperT vb hvb 0 2 s (B - t) (by rw [hlen0]; exact hs)
      (by rw [hlen2]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩) (eqPt s) (zpt t) hp hq
    have hside2 : T.side 2 (B - t) = geodPath x z t := by
      show geodPath x z (dist x z - (B - t)) = geodPath x z t
      rw [← hB]; ring_nf
    have hside0 : T.side 0 s = geodPath x y s := rfl
    rw [hside0, hside2, d_eq_z] at key
    exact key
  -- small comparison angles are `≤ γ`
  have hsmall : ∀ s t : ℝ, 0 < s → s ≤ A → s ≤ Real.pi / 2 → 0 < t → t ≤ B → t ≤ Real.pi / 2 →
      compAngle x (geodPath x y s) (geodPath x z t) ≤ γ := by
    intro s t hs0 hsA hs2 ht0 htB ht2
    have h1 : dist x (geodPath x y s) = s := hg1.dist_start ⟨hs0.le, hsA⟩
    have h2 : dist x (geodPath x z t) = t := hg2.dist_start ⟨ht0.le, htB⟩
    unfold compAngle
    rw [h1, h2]
    exact eucl_angle_le_sph hs0 ht0 (by linarith) hγ0 hγπ dist_nonneg
      (hcomp s ⟨hs0.le, hsA⟩ t ⟨ht0.le, htB⟩)
  -- the limsup
  unfold angleAt alexAngle
  rw [hg1.1]
  have hcob : (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun st : ℝ × ℝ => compAngle x (geodPath x y st.1) (geodPath x z st.2)) :=
    isCoboundedUnder_le_of_le _ (fun _ => compAngle_nonneg _ _ _)
  apply limsup_le_of_le hcob
  have hπ := Real.pi_pos
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (lt_min hA0 (by linarith : (0 : ℝ) < Real.pi / 2)))
    (Ioo_mem_nhdsGT (lt_min hB0 (by linarith : (0 : ℝ) < Real.pi / 2)))] with st hst
  exact hsmall st.1 st.2 hst.1.1 (hst.1.2.le.trans (min_le_left _ _))
    (hst.1.2.le.trans (min_le_right _ _)) hst.2.1 (hst.2.2.le.trans (min_le_left _ _))
    (hst.2.2.le.trans (min_le_right _ _))

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.CAT1_angle_comparison_proof
