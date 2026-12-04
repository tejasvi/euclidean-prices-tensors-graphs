module

public import CapsetPaper.Metric.Proof.CAT0Basic

/-!
# `ℓ₂` products of CAT(0) spaces are CAT(0)

`l2Prod_CAT0_proof : l2Prod_CAT0` [BH, II.1.16], for Mathlib's `WithLp 2 (X₁ × X₂)`
(`dist = √(d₁² + d₂²)`, `WithLp.prod_dist_eq_add`).

* Geodesics: `s ↦ (c₁(s D₁/D), c₂(s D₂/D))` for geodesics `cᵢ` of the factors.
* CN: a midpoint `m` of `y, z` in the product has midpoint components (the equality case of the
  triangle and Cauchy–Schwarz inequalities: `∑ ((aᵢ + bᵢ)² - Dᵢ²) + ∑ (aᵢ - bᵢ)² = 0` with
  `aᵢ = dᵢ(yᵢ, mᵢ)`, `bᵢ = dᵢ(mᵢ, zᵢ)`, `Dᵢ = dᵢ(yᵢ, zᵢ)`); then CN holds componentwise and adds up.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set

universe u v

theorem sqrt_eq_of_eq_sq' {v r : ℝ} (hr : 0 ≤ r) (h : v = r ^ 2) : Real.sqrt v = r := by
  rw [h, Real.sqrt_sq hr]

theorem l2_eta {α β : Type*} (x : WithLp 2 (α × β)) : WithLp.toLp 2 (x.fst, x.snd) = x := by
  cases x
  rfl

section L2

variable {X₁ : Type u} {X₂ : Type v} [MetricSpace X₁] [MetricSpace X₂]

/-- The `ℓ₂` distance on `WithLp 2 (X₁ × X₂)`. -/
theorem l2_dist (x y : WithLp 2 (X₁ × X₂)) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2, Real.sqrt_eq_rpow]
  norm_num

theorem l2_dist_sq (x y : WithLp 2 (X₁ × X₂)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [l2_dist, Real.sq_sqrt (by positivity)]

/-- Product of geodesic spaces is geodesic. -/
theorem l2_isGeodesicSpace (h₁ : IsGeodesicSpace X₁) (h₂ : IsGeodesicSpace X₂) :
    IsGeodesicSpace (WithLp 2 (X₁ × X₂)) := by
  intro x y
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hD0 | hDpos
  · have hxy : x = y := dist_eq_zero.1 hD0.symm
    subst hxy
    refine ⟨fun _ => x, rfl, rfl, ?_⟩
    intro s hs t ht
    rw [dist_self] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [hs0, ht0, dist_self, sub_zero, abs_zero]
  · obtain ⟨c₁, hc₁⟩ := h₁ x.fst y.fst
    obtain ⟨c₂, hc₂⟩ := h₂ x.snd y.snd
    set D := dist x y with hD
    set D₁ := dist x.fst y.fst with hD₁
    set D₂ := dist x.snd y.snd with hD₂
    have hDsq : D ^ 2 = D₁ ^ 2 + D₂ ^ 2 := l2_dist_sq x y
    have hD₁0 : 0 ≤ D₁ := dist_nonneg
    have hD₂0 : 0 ≤ D₂ := dist_nonneg
    have hDne : D ≠ 0 := hDpos.ne'
    have hD₁le : D₁ ≤ D := by nlinarith [sq_nonneg D₂]
    have hD₂le : D₂ ≤ D := by nlinarith [sq_nonneg D₁]
    refine ⟨fun s => WithLp.toLp 2 (c₁ (s * D₁ / D), c₂ (s * D₂ / D)), ?_, ?_, ?_⟩
    · simp only [zero_mul, zero_div, hc₁.1, hc₂.1, l2_eta]
    · have e1 : D * D₁ / D = D₁ := by field_simp
      have e2 : D * D₂ / D = D₂ := by field_simp
      show WithLp.toLp 2 (c₁ (D * D₁ / D), c₂ (D * D₂ / D)) = y
      rw [e1, e2, hc₁.2.1, hc₂.2.1, l2_eta]
    · intro s hs t ht
      have hmem : ∀ {r Dᵢ : ℝ}, 0 ≤ Dᵢ → Dᵢ ≤ D → r ∈ Icc (0 : ℝ) D → r * Dᵢ / D ∈ Icc 0 Dᵢ :=
        fun {r Dᵢ} h0 hle hr => ⟨div_nonneg (mul_nonneg hr.1 h0) hDpos.le, by
          rw [div_le_iff₀ hDpos]; nlinarith [hr.1, hr.2]⟩
      rw [l2_dist]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [hc₁.2.2 _ (hmem hD₁0 hD₁le hs) _ (hmem hD₁0 hD₁le ht),
        hc₂.2.2 _ (hmem hD₂0 hD₂le hs) _ (hmem hD₂0 hD₂le ht)]
      apply sqrt_eq_of_eq_sq' (abs_nonneg _)
      rw [show s * D₁ / D - t * D₁ / D = (s - t) * (D₁ / D) by ring,
        show s * D₂ / D - t * D₂ / D = (s - t) * (D₂ / D) by ring, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg hD₁0 hDpos.le), abs_of_nonneg (div_nonneg hD₂0 hDpos.le)]
      have : (|s - t| * (D₁ / D)) ^ 2 + (|s - t| * (D₂ / D)) ^ 2 =
          |s - t| ^ 2 * ((D₁ ^ 2 + D₂ ^ 2) / D ^ 2) := by field_simp
      rw [this, ← hDsq, div_self (pow_ne_zero 2 hDne), mul_one]

/-- In the `ℓ₂` product, a midpoint of `y, z` has midpoint components. -/
theorem l2_midpoint_components {y z m : WithLp 2 (X₁ × X₂)} (hm : IsMidpoint m y z) :
    IsMidpoint m.fst y.fst z.fst ∧ IsMidpoint m.snd y.snd z.snd := by
  obtain ⟨h1, h2⟩ := hm
  set a₁ := dist y.fst m.fst
  set a₂ := dist y.snd m.snd
  set b₁ := dist m.fst z.fst
  set b₂ := dist m.snd z.snd
  set D₁ := dist y.fst z.fst
  set D₂ := dist y.snd z.snd
  have ha : a₁ ^ 2 + a₂ ^ 2 = dist y z ^ 2 / 4 := by
    rw [← l2_dist_sq, h1]; ring
  have hb : b₁ ^ 2 + b₂ ^ 2 = dist y z ^ 2 / 4 := by
    rw [← l2_dist_sq, h2]; ring
  have hD : D₁ ^ 2 + D₂ ^ 2 = dist y z ^ 2 := (l2_dist_sq y z).symm
  have t₁ : D₁ ≤ a₁ + b₁ := dist_triangle _ _ _
  have t₂ : D₂ ≤ a₂ + b₂ := dist_triangle _ _ _
  have hD₁ : 0 ≤ D₁ := dist_nonneg
  have hD₂ : 0 ≤ D₂ := dist_nonneg
  have ha₁ : 0 ≤ a₁ := dist_nonneg
  have ha₂ : 0 ≤ a₂ := dist_nonneg
  have hb₁ : 0 ≤ b₁ := dist_nonneg
  have hb₂ : 0 ≤ b₂ := dist_nonneg
  have q₁ : 0 ≤ (a₁ + b₁) ^ 2 - D₁ ^ 2 := by
    have := mul_le_mul t₁ t₁ hD₁ (add_nonneg ha₁ hb₁)
    nlinarith [this]
  have q₂ : 0 ≤ (a₂ + b₂) ^ 2 - D₂ ^ 2 := by
    have := mul_le_mul t₂ t₂ hD₂ (add_nonneg ha₂ hb₂)
    nlinarith [this]
  -- the sum of four nonnegative terms vanishes
  have hsum : ((a₁ + b₁) ^ 2 - D₁ ^ 2) + ((a₂ + b₂) ^ 2 - D₂ ^ 2) + (a₁ - b₁) ^ 2 +
      (a₂ - b₂) ^ 2 = 0 := by
    have e : ((a₁ + b₁) ^ 2 - D₁ ^ 2) + ((a₂ + b₂) ^ 2 - D₂ ^ 2) + (a₁ - b₁) ^ 2 +
        (a₂ - b₂) ^ 2 = 2 * (a₁ ^ 2 + a₂ ^ 2) + 2 * (b₁ ^ 2 + b₂ ^ 2) - (D₁ ^ 2 + D₂ ^ 2) := by
      ring
    rw [e, ha, hb, hD]; ring
  have s₁ := sq_nonneg (a₁ - b₁)
  have s₂ := sq_nonneg (a₂ - b₂)
  have e₁ : (a₁ - b₁) ^ 2 = 0 := le_antisymm (by linarith) s₁
  have e₂ : (a₂ - b₂) ^ 2 = 0 := le_antisymm (by linarith) s₂
  have f₁ : (a₁ + b₁) ^ 2 = D₁ ^ 2 := by linarith
  have f₂ : (a₂ + b₂) ^ 2 = D₂ ^ 2 := by linarith
  have hab₁ : a₁ = b₁ := by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 e₁]
  have hab₂ : a₂ = b₂ := by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 e₂]
  have hs₁ : a₁ + b₁ = D₁ := by
    have h := congrArg Real.sqrt f₁
    rwa [Real.sqrt_sq (add_nonneg ha₁ hb₁), Real.sqrt_sq hD₁] at h
  have hs₂ : a₂ + b₂ = D₂ := by
    have h := congrArg Real.sqrt f₂
    rwa [Real.sqrt_sq (add_nonneg ha₂ hb₂), Real.sqrt_sq hD₂] at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show a₁ = D₁ / 2; linarith
  · show b₁ = D₁ / 2; linarith
  · show a₂ = D₂ / 2; linarith
  · show b₂ = D₂ / 2; linarith

end L2

/-- **`ℓ₂` products of CAT(0) spaces are CAT(0)** [BH, II.1.16]. -/
theorem l2Prod_CAT0_proof : l2Prod_CAT0.{u, v} := by
  intro X₁ X₂ _ _ h₁ h₂
  refine ⟨l2_isGeodesicSpace h₁.1 h₂.1, ?_⟩
  intro x y z m hm
  obtain ⟨hm₁, hm₂⟩ := l2_midpoint_components hm
  have c₁ := h₁.2 x.fst y.fst z.fst m.fst hm₁
  have c₂ := h₂.2 x.snd y.snd z.snd m.snd hm₂
  rw [l2_dist_sq x m, l2_dist_sq x y, l2_dist_sq x z, l2_dist_sq y z]
  linarith

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.l2Prod_CAT0_proof
