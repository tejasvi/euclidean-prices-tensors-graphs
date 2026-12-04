module

public import CapsetPaper.PartI.Euclid.FlatAdm

/-!
# Lemma 7.1: outside the unit disk the flat inequality fails

Paper, §7.1: for `0 < a, b ≤ 1` and `s = a² + b² > 1` take unit vectors with
`u₁ + a u₂ + b u₃ = 0` and the triangle `x₁ = R u₁`, `x₂ = a t u₂`, `x₃ = b t u₃`; the origin is a
weighted Fermat point, so `FW_{(1,a,b)}(x) = R + st`, while `W(x) = R + (t/2)(1 + √(2s - 1)) +
O(t²/R)`.

Lean (explicit, `t = 1`): `u₂ = (1, 0)`, `u₃ = (k, m)` with `k = (1 - s)/(2ab) ∈ [-1, 0)`,
`m = √(1 - k²)`, `u₁ = -(a u₂ + b u₃)`.
* `FW ≥ R + s`: `|p - xᵢ| ≥ ⟨uᵢ, xᵢ - p⟩` (Cauchy–Schwarz) and `∑ wᵢ uᵢ = 0`.
* `|x₂x₃| = √(2s - 1)`, and `|x₁x_m| ≤ R + X_m + w_m²/(2R)` with `X₂ = a(a + bk)`,
  `X₃ = b(b + ak)`, `X₂ + X₃ = 1` (the `O(t²/R)` term made explicit: `(R + X + w²/(2R))² -
  (R² + 2RX + w²) = (X + w²/(2R))² ≥ 0`).
* With `q = 2s - 1 > 1` and `R = 1 + s/(q - √q)`: `R + s - W ≥ (q - √q)/2 - s/(4R) > 0`.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Geom

/-- Cauchy–Schwarz in coordinates: for a unit vector `(u₀, u₁)`,
`u₀ A + u₁ B ≤ √(A² + B²)`. -/
theorem coord_cs {u₀ u₁ A B : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2 = 1) :
    u₀ * A + u₁ * B ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (u₀ * B - u₁ * A)]

/-- The explicit bound replacing `O(t²/R)`: `√(R² + 2RX + w²) ≤ R + X + w²/(2R)` for `R > 0`
and `R + X ≥ 0`. -/
theorem sqrt_bound {R X w : ℝ} (hR : 0 < R) (hRX : 0 ≤ R + X) :
    Real.sqrt (R ^ 2 + 2 * R * X + w ^ 2) ≤ R + X + w ^ 2 / (2 * R) := by
  have hE : 0 ≤ w ^ 2 / (2 * R) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have h2RE : 2 * R * (w ^ 2 / (2 * R)) = w ^ 2 := by field_simp
  nlinarith [sq_nonneg (X + w ^ 2 / (2 * R))]

theorem neg_one_le_of_sq_le_one {t : ℝ} (h : t ^ 2 ≤ 1) : -1 ≤ t := by nlinarith

theorem nonneg_R_add_mul {R a t : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : -1 ≤ t) :
    0 ≤ R + a * t := by
  nlinarith [mul_nonneg ha (show 0 ≤ t + 1 by linarith)]

/-- The triangle of Lemma 7.1: `x₁ = R u₁`, `x₂ = a u₂`, `x₃ = b u₃` with `u₂ = (1, 0)`,
`u₃ = (k, m)`, `u₁ = -(a u₂ + b u₃)`. -/
noncomputable def flatFailPts (a b k m R : ℝ) : Fin 3 → E2 :=
  ![mkE2 (-(a + b * k) * R) (-(b * m) * R), mkE2 a 0, mkE2 (b * k) (b * m)]

/-- The origin is a weighted Fermat point: `FW_{(1,a,b)} ≥ R + a² + b²`. -/
theorem flatFail_FW {a b k m R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu1 : (a + b * k) ^ 2 + (b * m) ^ 2 = 1) (hkm : k ^ 2 + m ^ 2 = 1) :
    R + (a ^ 2 + b ^ 2) ≤ FW ![1, a, b] (flatFailPts a b k m R) := by
  refine le_ciInf fun p => ?_
  simp only [fw, Fin.sum_univ_three, flatFailPts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [dist_comm p, dist_comm p, dist_comm p, E2_dist_eq, E2_dist_eq, E2_dist_eq]
  simp only [mkE2_zero, mkE2_one]
  have e1 := coord_cs (u₀ := -(a + b * k)) (u₁ := -(b * m)) (A := -(a + b * k) * R - p 0)
    (B := -(b * m) * R - p 1) (by linear_combination hu1)
  have e2 := coord_cs (u₀ := 1) (u₁ := 0) (A := a - p 0) (B := 0 - p 1) (by norm_num)
  have e3 := coord_cs (u₀ := k) (u₁ := m) (A := b * k - p 0) (B := b * m - p 1) hkm
  have key : -(a + b * k) * (-(a + b * k) * R - p 0) + -(b * m) * (-(b * m) * R - p 1) +
      a * (1 * (a - p 0) + 0 * (0 - p 1)) + b * (k * (b * k - p 0) + m * (b * m - p 1)) =
      R + (a ^ 2 + b ^ 2) := by
    linear_combination R * hu1 + b ^ 2 * hkm
  have e2' := mul_le_mul_of_nonneg_left e2 ha
  have e3' := mul_le_mul_of_nonneg_left e3 hb
  linarith

/-- `W ≤ R + 1/2 + s/(4R) + √(2s - 1)/2` for the triangle of Lemma 7.1 (`R ≥ 1`). -/
theorem flatFail_W {a b k m R : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hR : 1 ≤ R)
    (hu1 : (a + b * k) ^ 2 + (b * m) ^ 2 = 1) (hkm : k ^ 2 + m ^ 2 = 1)
    (hkab : 2 * a * b * k = 1 - (a ^ 2 + b ^ 2)) :
    halfPerim (flatFailPts a b k m R) ≤
      R + 1 / 2 + (a ^ 2 + b ^ 2) / (4 * R) + Real.sqrt (2 * (a ^ 2 + b ^ 2) - 1) / 2 := by
  have hRpos : 0 < R := by linarith
  simp only [halfPerim, flatFailPts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [E2_dist_eq, E2_dist_eq, E2_dist_eq]
  simp only [mkE2_zero, mkE2_one]
  have d12 : (-(a + b * k) * R - a) ^ 2 + (-(b * m) * R - 0) ^ 2 =
      R ^ 2 + 2 * R * (a * (a + b * k)) + a ^ 2 := by linear_combination R ^ 2 * hu1
  have d13 : (-(a + b * k) * R - b * k) ^ 2 + (-(b * m) * R - b * m) ^ 2 =
      R ^ 2 + 2 * R * (b * (b + a * k)) + b ^ 2 := by
    linear_combination R ^ 2 * hu1 + (2 * R * b ^ 2 + b ^ 2) * hkm
  have d23 : (a - b * k) ^ 2 + (0 - b * m) ^ 2 = 2 * (a ^ 2 + b ^ 2) - 1 := by
    linear_combination b ^ 2 * hkm - hkab
  rw [d12, d13, d23]
  have hX2 : 0 ≤ R + a * (a + b * k) := by
    have h1 : (a + b * k) ^ 2 ≤ 1 := by have := sq_nonneg (b * m); linarith [hu1]
    exact nonneg_R_add_mul hR ha.le ha1 (neg_one_le_of_sq_le_one h1)
  have hb3 : (b + a * k) ^ 2 + (a * m) ^ 2 = 1 := by
    linear_combination a ^ 2 * hkm + hkab
  have hX3 : 0 ≤ R + b * (b + a * k) := by
    have h1 : (b + a * k) ^ 2 ≤ 1 := by have := sq_nonneg (a * m); linarith [hb3]
    exact nonneg_R_add_mul hR hb.le hb1 (neg_one_le_of_sq_le_one h1)
  have b2 := sqrt_bound (w := a) hRpos hX2
  have b3 := sqrt_bound (w := b) hRpos hX3
  have hsum : a * (a + b * k) + b * (b + a * k) = 1 := by linear_combination hkab
  have hfrac : a ^ 2 / (2 * R) + b ^ 2 / (2 * R) = 2 * ((a ^ 2 + b ^ 2) / (4 * R)) := by
    field_simp; ring
  linarith

/-- **Lemma 7.1.** -/
theorem lemma_7_1 : Lemma7_1 := by
  intro a b ha ha1 hb hb1 hs
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = (1 - (a ^ 2 + b ^ 2)) / (2 * (a * b)) := ⟨_, rfl⟩
  have hab : 0 < a * b := mul_pos ha hb
  have hk1 : -1 ≤ k := by
    rw [hkdef, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos ha hb]
  have hkab : 2 * a * b * k = 1 - (a ^ 2 + b ^ 2) := by rw [hkdef]; field_simp
  have hk0 : k ≤ 0 := by
    rw [hkdef]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = Real.sqrt (1 - k ^ 2) := ⟨_, rfl⟩
  have hm2 : m ^ 2 = 1 - k ^ 2 := by rw [hmdef]; exact Real.sq_sqrt (by nlinarith)
  have hkm : k ^ 2 + m ^ 2 = 1 := by linarith
  have hu1 : (a + b * k) ^ 2 + (b * m) ^ 2 = 1 := by
    linear_combination b ^ 2 * hkm + hkab
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 2 * (a ^ 2 + b ^ 2) - 1 := ⟨_, rfl⟩
  have hq1 : 1 < q := by linarith
  have hsq : Real.sqrt q < q := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = q - Real.sqrt q := ⟨_, rfl⟩
  have hδpos : 0 < δ := by linarith
  have hspos : 0 < a ^ 2 + b ^ 2 := by positivity
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 + (a ^ 2 + b ^ 2) / δ := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (a ^ 2 + b ^ 2) / δ := div_nonneg hspos.le hδpos.le
    linarith
  have hRpos : 0 < R := by linarith
  refine ⟨flatFailPts a b k m R, ?_⟩
  have hFW := flatFail_FW (R := R) ha.le hb.le hu1 hkm
  have hW := flatFail_W ha hb ha1 hb1 hR1 hu1 hkm hkab
  rw [← hqdef] at hW
  have hfin : (a ^ 2 + b ^ 2) / (4 * R) < δ / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : a ^ 2 + b ^ 2 < δ * R := by
      rw [hRdef, mul_add, mul_one, mul_div_cancel₀ _ hδpos.ne']
      linarith
    nlinarith
  linarith

end CapsetPaper.PartI.Euclid

end
