module

public import CapsetPaper.PartIII.Stars.Cert
public import CapsetPaper.PartIII.Stars.Lemma

/-!
# Lemma 9.12, Theorem 9.13 and Remark 9.14: proofs

Lemma 9.12 from `lem912_rec`, `root_exists_unique` and `theta_ge_of_rec`. Theorem 9.13 from the
certificate (`starFamily_compatible`, `starFamily_counts`) and Lemma 9.12 with `q = 9`, `d = 6`.
The bracket of `r_9`, and of the root `ρ` of `x^6 = 15x + 35` in Remark 9.14, comes from exact
rational evaluation (`norm_num`) and a scaling argument that locates the positive root
(`lt_root9`, `root9_lt`, `lt_rho`, `rho_lt`).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

theorem exu_of_iff {p q : ℝ → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃! x, p x) : ∃! x, q x := by
  obtain ⟨x, hx, hu⟩ := hp
  exact ⟨x, (h x).mp hx, fun y hy => hu y ((h y).mpr hy)⟩

/-- **Lemma 9.12**. -/
theorem lemma_9_12 : Lemma_9_12 := by
  intro n d hn F hF
  refine ⟨lem912_rec hn F hF, fun h => ?_, fun r hr hroot => ?_⟩
  · obtain ⟨j₀, hj₀, hc⟩ := h
    exact root_exists_unique d (fun j => (starCount F j : ℝ)) (fun j => Nat.cast_nonneg _) j₀ hj₀
      (by exact_mod_cast hc)
  · exact theta_ge_of_rec (fun j => starCount F j) (lem912_rec hn F hF) r hr hroot

/-! ## The polynomial `x^6 - 2x^3 - 3x^2 - 37` -/

theorem sum_starFamily (x : ℝ) :
    ∑ j ∈ Finset.range 6, (starCount starFamily j : ℝ) * x ^ j = 2 * x ^ 3 + 3 * x ^ 2 + 37 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := starFamily_counts
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5]
  push_cast
  ring

/-- A positive `x` with `x^6 < 2x^3 + 3x^2 + 37` lies below every positive root. -/
theorem lt_root9 {r x : ℝ} (hr : 0 < r) (hroot : r ^ 6 = 2 * r ^ 3 + 3 * r ^ 2 + 37) (hx : 0 < x)
    (hxp : x ^ 6 < 2 * x ^ 3 + 3 * x ^ 2 + 37) : x < r := by
  by_contra h
  have hrx : r ≤ x := le_of_not_gt h
  obtain ⟨k, hk, hkx⟩ : ∃ k : ℝ, 1 ≤ k ∧ x = k * r :=
    ⟨x / r, by rw [le_div_iff₀ hr]; linarith, by field_simp⟩
  subst hkx
  have hk3 : k ^ 3 ≤ k ^ 6 := pow_le_pow_right₀ hk (by norm_num)
  have hk2 : k ^ 2 ≤ k ^ 6 := pow_le_pow_right₀ hk (by norm_num)
  have hk0 : 1 ≤ k ^ 6 := one_le_pow₀ hk
  have e : (k * r) ^ 6 = k ^ 6 * (2 * r ^ 3 + 3 * r ^ 2 + 37) := by rw [mul_pow, hroot]
  have h3 := mul_le_mul_of_nonneg_left hk3 (le_of_lt (pow_pos hr 3))
  have h2 := mul_le_mul_of_nonneg_left hk2 (le_of_lt (pow_pos hr 2))
  have : 2 * (k * r) ^ 3 + 3 * (k * r) ^ 2 + 37 ≤ (k * r) ^ 6 := by
    rw [e, mul_pow, mul_pow]
    nlinarith
  linarith

/-- A positive `x` with `x^6 > 2x^3 + 3x^2 + 37` lies above every positive root. -/
theorem root9_lt {r x : ℝ} (hr : 0 < r) (hroot : r ^ 6 = 2 * r ^ 3 + 3 * r ^ 2 + 37) (hx : 0 < x)
    (hxp : 2 * x ^ 3 + 3 * x ^ 2 + 37 < x ^ 6) : r < x := by
  by_contra h
  have hxr : x ≤ r := le_of_not_gt h
  obtain ⟨k, hk, hkr⟩ : ∃ k : ℝ, 1 ≤ k ∧ r = k * x :=
    ⟨r / x, by rw [le_div_iff₀ hx]; linarith, by field_simp⟩
  subst hkr
  have hk3 : k ^ 3 ≤ k ^ 6 := pow_le_pow_right₀ hk (by norm_num)
  have hk2 : k ^ 2 ≤ k ^ 6 := pow_le_pow_right₀ hk (by norm_num)
  have hk0 : 1 ≤ k ^ 6 := one_le_pow₀ hk
  have h3 := mul_le_mul_of_nonneg_left hk3 (le_of_lt (pow_pos hx 3))
  have h2 := mul_le_mul_of_nonneg_left hk2 (le_of_lt (pow_pos hx 2))
  have hk6 : 0 < k ^ 6 := by positivity
  have h6 := mul_lt_mul_of_pos_left hxp hk6
  rw [mul_pow, mul_pow, mul_pow] at hroot
  nlinarith

/-- Zhu's bound `65^{1/6} = 2.00517…`. -/
theorem zhu65_bounds : (200517 / 10 ^ 5 : ℝ) ≤ (65 : ℝ) ^ ((1 : ℝ) / 6) ∧
    (65 : ℝ) ^ ((1 : ℝ) / 6) < 200518 / 10 ^ 5 := by
  have hz : 0 ≤ (65 : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by norm_num) _
  have h6 : ((65 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 65 := by
    rw [show ((1 : ℝ) / 6) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  constructor
  · by_contra h
    have hlt : (65 : ℝ) ^ ((1 : ℝ) / 6) < 200517 / 10 ^ 5 := lt_of_not_ge h
    have h' := pow_lt_pow_left₀ hlt hz (by norm_num : (6 : ℕ) ≠ 0)
    rw [h6] at h'
    norm_num at h'
  · by_contra h
    have hle : (200518 / 10 ^ 5 : ℝ) ≤ (65 : ℝ) ^ ((1 : ℝ) / 6) := le_of_not_gt h
    have h' := pow_le_pow_left₀ (by norm_num) hle 6
    rw [h6] at h'
    norm_num at h'

/-- **Theorem 9.13**. -/
theorem thm_9_13 : Thm_9_13 := by
  have hn : (1 : ℕ) ≤ 4 := by norm_num
  have hrec : ∀ t : ℕ, ∑ j ∈ Finset.range 6, starCount starFamily j * alphaPow 9 (t + j) ≤
      alphaPow 9 (t + 6) := fun t => lem912_rec (n := 4) hn starFamily starFamily_compatible t
  refine ⟨starFamily_card, starFamily_compatible, starFamily_counts, fun t => ?_, ?_,
    zhu65_bounds, fun r hr hroot => ?_⟩
  · have h := hrec t
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := starFamily_counts
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5,
      Nat.add_zero] at h
    omega
  · obtain ⟨h0, -⟩ := starFamily_counts
    refine exu_of_iff (fun r => ?_)
      (root_exists_unique 6 (fun j => (starCount starFamily j : ℝ)) (fun j => Nat.cast_nonneg _)
        0 (by norm_num) (by rw [h0]; norm_num))
    rw [sum_starFamily]
  · have h2 : (2 : ℝ) < r := lt_root9 hr hroot (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact theta_ge_of_rec (n := 4) (fun j => starCount starFamily j) hrec r hr
        (by rw [sum_starFamily]; exact hroot)
    · have h65 : (65 : ℝ) < r ^ 6 := by
        rw [hroot]
        nlinarith [pow_pos hr 2, pow_pos hr 3, sq_nonneg (r - 2)]
      calc (65 : ℝ) ^ ((1 : ℝ) / 6) < (r ^ 6) ^ ((1 : ℝ) / 6) :=
            Real.rpow_lt_rpow (by norm_num) h65 (by norm_num)
        _ = r := by
            rw [show ((1 : ℝ) / 6) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
            exact Real.pow_rpow_inv_natCast hr.le (by norm_num)
    · exact lt_root9 hr hroot (by norm_num) (by norm_num)
    · exact root9_lt hr hroot (by norm_num) (by norm_num)

/-! ## Remark 9.14 -/

/-- A positive `x` with `x^6 < 15x + 35` lies below every positive root of `x^6 = 15x + 35`. -/
theorem lt_rho {ρ x : ℝ} (hρ : 0 < ρ) (hroot : ρ ^ 6 = 15 * ρ + 35) (hx : 0 < x)
    (hxp : x ^ 6 < 15 * x + 35) : x < ρ := by
  by_contra h
  have hρx : ρ ≤ x := le_of_not_gt h
  obtain ⟨k, hk, hkx⟩ : ∃ k : ℝ, 1 ≤ k ∧ x = k * ρ :=
    ⟨x / ρ, by rw [le_div_iff₀ hρ]; linarith, by field_simp⟩
  subst hkx
  have hk1 : k ≤ k ^ 6 := le_self_pow₀ hk (by norm_num)
  have hk0 : 1 ≤ k ^ 6 := one_le_pow₀ hk
  have h1 := mul_le_mul_of_nonneg_left hk1 hρ.le
  have : 15 * (k * ρ) + 35 ≤ (k * ρ) ^ 6 := by
    rw [mul_pow, hroot]
    nlinarith
  linarith

/-- A positive `x` with `x^6 > 15x + 35` lies above every positive root of `x^6 = 15x + 35`. -/
theorem rho_lt {ρ x : ℝ} (hρ : 0 < ρ) (hroot : ρ ^ 6 = 15 * ρ + 35) (hx : 0 < x)
    (hxp : 15 * x + 35 < x ^ 6) : ρ < x := by
  by_contra h
  have hxρ : x ≤ ρ := le_of_not_gt h
  obtain ⟨k, hk, hkρ⟩ : ∃ k : ℝ, 1 ≤ k ∧ ρ = k * x :=
    ⟨ρ / x, by rw [le_div_iff₀ hx]; linarith, by field_simp⟩
  subst hkρ
  have hk1 : k ≤ k ^ 6 := le_self_pow₀ hk (by norm_num)
  have hk0 : 1 ≤ k ^ 6 := one_le_pow₀ hk
  have h1 := mul_le_mul_of_nonneg_left hk1 hx.le
  have hk6 : 0 < k ^ 6 := by positivity
  have h6 := mul_lt_mul_of_pos_left hxp hk6
  rw [mul_pow] at hroot
  nlinarith

/-- **Remark 9.14**, its mathematical claims. -/
theorem remark_9_14 : Remark_9_14 := by
  refine ⟨?_, fun ρ hρ hroot => ?_, fun x => by ring, fun x hx => ?_,
    fun ρ r hρ hρ6 hr hr6 => ?_⟩
  · have hsum : ∀ x : ℝ, ∑ j ∈ Finset.range 6,
        (if j = 0 then (35 : ℝ) else if j = 1 then 15 else 0) * x ^ j = 15 * x + 35 := by
      intro x
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      ring
    refine exu_of_iff (fun ρ => ?_)
      (root_exists_unique 6 (fun j => if j = 0 then (35 : ℝ) else if j = 1 then 15 else 0)
        (fun j => by split_ifs <;> norm_num) 0 (by norm_num) (by norm_num))
    rw [hsum]
  · have hlo : (20056069304 / 10 ^ 10 : ℝ) < ρ := lt_rho hρ hroot (by norm_num) (by norm_num)
    have hhi : ρ < 20056069305 / 10 ^ 10 := rho_lt hρ hroot (by norm_num) (by norm_num)
    refine ⟨hlo, hhi, fun r hr hr6 => ?_⟩
    have hr9 : (2006351805699389 / 10 ^ 15 : ℝ) < r := lt_root9 hr hr6 (by norm_num) (by norm_num)
    linarith
  · have h1 : 0 < x - 2 := by linarith
    have h2 : 0 < 2 * x ^ 2 + 7 * x - 1 := by nlinarith
    have h3 : (2 * x ^ 3 + 3 * x ^ 2 + 37) - (15 * x + 35) = (x - 2) * (2 * x ^ 2 + 7 * x - 1) := by
      ring
    have := mul_pos h1 h2
    linarith
  · have hlo : (20056069304 / 10 ^ 10 : ℝ) < ρ := lt_rho hρ hρ6 (by norm_num) (by norm_num)
    have hhi : ρ < 20056069305 / 10 ^ 10 := rho_lt hρ hρ6 (by norm_num) (by norm_num)
    have hrlo : (2006351805699389 / 10 ^ 15 : ℝ) < r := lt_root9 hr hr6 (by norm_num) (by norm_num)
    have hrhi : r < 2006351805699390 / 10 ^ 15 := root9_lt hr hr6 (by norm_num) (by norm_num)
    obtain ⟨hz1, hz2⟩ := zhu65_bounds
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end CapsetPaper.Shannon
