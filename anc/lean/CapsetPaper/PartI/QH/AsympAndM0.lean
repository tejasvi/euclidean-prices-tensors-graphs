import CapsetPaper.PartI.QH.Balanced

/-!
# Proposition 7.8 (asymptotic constant `5/16`) and Remark 7.9 (explicit `m₀ = 6279`, `2691/m`)

Source: Paper II v7 (`FINAL_8`), §7.7 (`prop:asympconst`, `rem:explicitm0`).

* **Proposition 7.8** (`prop78_balanced`, `prop78_oddcubic`, `prop78_corner`): assuming `(H1)` (at `K`
  and `AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` — and `H_zhou K`
  (Theorem 8.3 / `(H14)`) for the first two bounds — there exist absolute constants (uniform in `K`
  and the format) such that:
  - `log₂ U_K(n) / W ≤ Kb + (5 + C δ^{1/4}) δ² / Kb` (`Kb = 1/2 - δ`) for `0 < δ ≤ δ₀` (proved with
    witnesses `δ₀ = 10⁻⁶`, `C = 112`);
  - `σ_{2m+1}(K) ≤ m + (5/16 + C m^{-1/4}) / m` for `m ≥ m₀` (witnesses `m₀ = 500000`, `C = 7`);
  - without `H_zhou`, for every `0 < ε ≤ ε₀`, `D ≥ 1`, and 3-tensor `T` with local ranks at most
    `(D, D, D^ε)`, `R̃(T) ≤ D^{1 + (5/16 + C √ε) ε²}` (witnesses `ε₀ = 1/100`, `C = 4`; this finite-`D`
    bound is strictly stronger than the `D^{e+o(1)}` formulation of `e(ε)`).
* **Remark 7.9** (`rem79_m0_6279`, `rem79_uniform_2691`): under the same hypotheses as Corollary 7.5
  (`(H1)` at `K` and `AlgebraicClosure K`, `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and
  `H_zhou K`):
  - Corollary 7.5's upper bound `σ_{2m+1}(K) ≤ m + 2/(g₀ m) < m + 3.1/m` holds for every `m ≥ 6279`
    (exact arithmetic via `liu_alt_explicit` with `κ = 50`, `C₃ = 38.9833`, `μ = C₃ √(k/2)`);
  - combined with Liu's first bound `σ_{2m+1}(K) ≤ m + 3/7` ([Liu26, Theorem 4.1], passed as the
    named hypothesis `H_liu_odd_first K` for `1 ≤ m < 6279`), `σ_{2m+1}(K) ≤ m + 2691 / m` for every
    `m ≥ 1`.
-/

namespace CapsetPaper.PartI.QH

open Set Finset CapsetPaper.Geom CapsetPaper.PartI CapsetPaper.Tensor

universe u

/-! ### Proposition 7.8: asymptotic constant `5/16` -/

set_option maxHeartbeats 1000000 in
/-- Geometric core for Proposition 7.8 (`5/16` constant): for `0 < δ ≤ 10⁻⁶`,
`∃ y, (H(y) ≤ K ∨ ∃ i, a i < 4 δ ∧ H(y) ≤ K + (5/16 + 7 δ^{1/4}) a_i² / K)`. -/
theorem balanced_infH_asymp {Kf : Type u} [Field Kf] (hcalc : H_calc Kf)
    (hcalcK : H_calc (AlgebraicClosure Kf)) (hlim : H_limits Kf)
    (hfield : H_field Kf (AlgebraicClosure Kf)) (hgeod : H_geod Kf) (hcat : H_cat Kf)
    (hpatch : H_patch Kf) (htri : H_tripod (AlgebraicClosure Kf))
    {Y : Type} [MetricSpace Y] (P : SpectralSpace Kf Y) (hHad : IsHadamard Y)
    {k : ℕ} [NeZero k] (x : Fin k → Y) (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1)
    (hδpos : 0 < balance a) (hδle : balance a ≤ 1 / 1000000)
    (hd1 : ∀ i j, dist (x i) (x j) ≤ 1)
    (hδ3 : ∀ i j l, δ3 P ![x i, x j, x l] ≤ 1)
    (hqm : ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
      ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) :
    let δ := balance a
    let K := 1 / 2 - δ
    ∃ y : Y, (∑ i, a i * dist (x i) y ≤ K) ∨
      ∃ i : Fin k, a i < 4 * δ ∧
        ∑ i', a i' * dist (x i') y ≤ K + (5 / 16 + 7 * δ ^ (1 / 4 : ℝ)) * a i ^ 2 / K := by
  intro δ K
  by_cases hex : ∃ y : Y, ∑ i, a i * dist (x i) y ≤ K
  · obtain ⟨y, hy⟩ := hex; exact ⟨y, Or.inl hy⟩
  push Not at hex
  set ζ : ℝ := δ ^ (1 / 4 : ℝ) with hζdef
  have hζpos : 0 < ζ := Real.rpow_pos_of_pos hδpos _
  have hζsq : ζ ^ 2 = Real.sqrt δ := by
    rw [hζdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]
    norm_num; rfl
  have hζ4 : ζ ^ 4 = δ := by
    rw [hζdef, ← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]
    norm_num; rfl
  have hsqδ : Real.sqrt δ ≤ 1 / 1000 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hζ_le : ζ ≤ 1 / 30 := by
    have h1 : ζ ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by rw [hζsq]; linarith
    exact le_of_sq_le_sq' (by norm_num) h1
  have hrtpos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδpos
  have hrtsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδpos.le
  set μ : ℝ := 40 / Real.sqrt δ with hμdef
  have hμpos : 0 < μ := by positivity
  have hKge : 2 / 5 ≤ K := by dsimp only [K, δ]; linarith
  have hCμ : (80 : ℝ) ^ 2 / (2 * μ) = 80 * Real.sqrt δ := by rw [hμdef]; field_simp; ring
  have h2δμ : 2 * δ * μ = 80 * Real.sqrt δ := by rw [hμdef]; field_simp; rw [hrtsq]; ring
  set K₁ : ℝ := K - (80 : ℝ) ^ 2 / (2 * μ) with hK1def
  have hK1_ge : K / 2 ≤ K₁ := by rw [hK1def, hCμ]; linarith
  have hK1_pos : 0 < K₁ := by linarith
  have hcase1 : 2 * δ * (50 + μ) ≤ K₁ := by
    have : 2 * δ * (50 + μ) = 100 * δ + 2 * δ * μ := by ring
    rw [this, h2δμ, hK1def, hCμ]; linarith
  have hc0_le : ∀ η : ℝ, 0 < η → η < 1 - 4 * K ^ 2 → (50 + μ) * η ≤ (1 - η) / 2 := by
    intro η hηpos hηlt
    have hη4 : η < 4 * δ := by
      have h1 : 1 - 4 * K ^ 2 = 4 * δ - 4 * δ ^ 2 := by dsimp only [K, δ]; ring
      have h2 : 0 ≤ 4 * δ ^ 2 := by positivity
      linarith
    have h1 : (50 + μ) * η ≤ (50 + μ) * (4 * δ) :=
      mul_le_mul_of_nonneg_left hη4.le (by positivity)
    have h2 : (50 + μ) * (4 * δ) = 200 * δ + 2 * (2 * δ * μ) := by ring
    rw [h2, h2δμ] at h1
    linarith
  have hDhalf : 1 / 2 ≤ 4 * K ^ 2 := by nlinarith
  obtain ⟨y, D, η, zS, hS, aS, hDlo, hD1, hηeq, hηpos, hηlt, hzS_ge, hzS_half, hh0, hhz, ha2,
      ⟨iS, hiS⟩, hqh, hqha, hHy⟩ :=
    balanced_geo_master hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x a ha hsum hδpos
      hd1 hδ3 hqm hex thirtytwo_div_g0_le (by norm_num : (0 : ℝ) < 80) hμpos hDhalf hc0_le
      hcase1
      (fun iA iB i hdiam hDlo' hηpos' _ ht =>
        tight_bound_50_80 hHad.1 hDlo' (hd1 iA iB) (hdiam iA i) (hdiam iB i) hηpos'.le
          (fun wA wB wX hA hB hX => quad_mass_three hqm iA iB i hA hB hX) ht)
  have hHy' : (∑ i, a i * dist (x i) y) - K ≤ aS * hS - K₁ * η - (aS - 2 * δ) * zS := hHy
  rcases le_or_gt (4 * δ) aS with ha4 | halt4
  · exfalso
    have h16 : 16 * δ ≤ K₁ * g0 := by have := g0_bounds.1; nlinarith
    have hzSpos : 0 < zS := lt_of_lt_of_le (mul_pos (by positivity) hηpos) hzS_ge
    have hle0 := balanced_case2_ge4 hδpos hK1_pos hzSpos hh0 hhz ha4 h16 hqh
    linarith [hex y]
  · refine ⟨y, Or.inr ⟨iS, by rwa [hiS], ?_⟩⟩
    have hzS0 : 0 ≤ zS := by linarith [mul_pos (by positivity : (0 : ℝ) < 50 + μ) hηpos]
    have hdrop : 0 ≤ (aS - 2 * δ) * zS := mul_nonneg (by linarith) hzS0
    have hH_drop : (∑ i, a i * dist (x i) y) - K ≤ aS * hS - K₁ * η := by linarith
    have hη4 : η < 4 * δ := by
      have h1 : 1 - 4 * K ^ 2 = 4 * δ - 4 * δ ^ 2 := by dsimp only [K, δ]; ring
      have h2 : 0 ≤ 4 * δ ^ 2 := by positivity
      linarith
    -- `hS ≤ 5 √δ = 5 ζ²`
    have hh_le5 : hS ≤ 5 * ζ ^ 2 := by
      have hzh1 : zS + hS ≤ 1 := by linarith
      have hsq1 : (g0 / 4) * hS ^ 2 ≤ η := by
        rcases eq_or_lt_of_le hh0 with hh0' | hhpos
        · rw [← hh0']; norm_num; exact hηpos.le
        · have h1 : (g0 / 4) * hS ^ 2 / 1 ≤ (g0 / 4) * hS ^ 2 / (zS + hS) :=
            div_le_div_of_nonneg_left (by have := g0_pos; positivity) (by linarith) hzh1
          rw [div_one] at h1; exact h1.trans hqh
      have hsq2 : hS ^ 2 ≤ (5 * ζ ^ 2) ^ 2 := by
        have hg0lo : 64 / 100 ≤ g0 := by linarith [g0_bounds.1]
        have hζ2sq : (ζ ^ 2) ^ 2 = δ := by rw [hζsq, hrtsq]
        have h1 : (16 / 100 : ℝ) * hS ^ 2 ≤ (g0 / 4) * hS ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg hS)
        have h2 : (5 * ζ ^ 2) ^ 2 = 25 * δ := by rw [mul_pow, hζ2sq]; ring
        linarith
      exact le_of_sq_le_sq' (by positivity) hsq2
    rw [hiS]
    rcases le_or_gt ζ zS with hbig | hsmall
    · -- Case A: `zS ≥ ζ` — apply `eq:qhinf` (`hqha`)
      have h2hz : 2 * hS / zS ≤ 10 * ζ := by
        have h1 : 2 * hS / zS ≤ 2 * (5 * ζ ^ 2) / ζ := by
          calc 2 * hS / zS ≤ 2 * (5 * ζ ^ 2) / zS :=
                div_le_div_of_nonneg_right (by linarith) (by linarith)
            _ ≤ 2 * (5 * ζ ^ 2) / ζ := div_le_div_of_nonneg_left (by positivity) hζpos hbig
        have h2 : 2 * (5 * ζ ^ 2) / ζ = 10 * ζ := by field_simp; ring
        linarith
      have hD2h : D + 2 * hS ≤ 1 + 10 * ζ ^ 2 := by linarith
      set G : ℝ := (5 + 10 * ζ) * (1 + 10 * ζ ^ 2) / 4 with hGdef
      have hGpos : 0 < G := by positivity
      have hη_ge : hS ^ 2 / G ≤ η := by
        have h1 : hS ^ 2 / (5 + 10 * ζ) ≤ hS ^ 2 / (5 + 2 * hS / zS) :=
          div_le_div_of_nonneg_left (sq_nonneg hS) (by positivity) (by linarith)
        have h2 : 4 / (1 + 10 * ζ ^ 2) ≤ 4 / (D + 2 * hS) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) hD2h
        have h3 : (hS ^ 2 / (5 + 10 * ζ)) * (4 / (1 + 10 * ζ ^ 2)) ≤
            (hS ^ 2 / (5 + 2 * hS / zS)) * (4 / (D + 2 * hS)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 : (hS ^ 2 / (5 + 10 * ζ)) * (4 / (1 + 10 * ζ ^ 2)) = hS ^ 2 / G := by
          rw [hGdef]; field_simp
        linarith
      have hquad : aS * hS - K₁ * η ≤ aS ^ 2 * G / (4 * K₁) := by
        have h1 : K₁ * (hS ^ 2 / G) ≤ K₁ * η := mul_le_mul_of_nonneg_left hη_ge hK1_pos.le
        have hid : aS ^ 2 * G / (4 * K₁) - (aS * hS - K₁ * (hS ^ 2 / G)) =
            (K₁ / G) * (hS - aS * G / (2 * K₁)) ^ 2 := by
          have hK10 : K₁ ≠ 0 := hK1_pos.ne'
          have hG0 : G ≠ 0 := hGpos.ne'
          field_simp; ring
        have hnn : 0 ≤ (K₁ / G) * (hS - aS * G / (2 * K₁)) ^ 2 := by positivity
        linarith
      -- `G / (4 K₁) ≤ (5 / 16 + 7 ζ) / K`
      have hζ2 : ζ ^ 2 ≤ ζ / 30 := by
        have := mul_le_mul_of_nonneg_left hζ_le hζpos.le; rw [← sq] at this; linarith
      have hζ3 : ζ ^ 3 ≤ ζ / 900 := by
        have h1 := mul_le_mul_of_nonneg_left hζ2 hζpos.le
        have h2 : ζ * ζ ^ 2 = ζ ^ 3 := by ring
        have h3 : ζ * (ζ / 30) = ζ ^ 2 / 30 := by ring
        linarith
      have hG4 : G / 4 ≤ 5 / 16 + ζ := by
        have hexp : G / 4 = 5 / 16 + (10 * ζ + 50 * ζ ^ 2 + 100 * ζ ^ 3) / 16 := by rw [hGdef]; ring
        rw [hexp]; linarith
      have hK1_inv : K ≤ K₁ * (1 + 400 * ζ ^ 2) := by
        rw [hK1def, hCμ, ← hζsq]
        have hζ2_le : ζ ^ 2 ≤ 1 / 900 := by linarith
        have hexp : (K - 80 * ζ ^ 2) * (1 + 400 * ζ ^ 2) - K =
            (400 * K - 80 - 32000 * ζ ^ 2) * ζ ^ 2 := by ring
        have hpos1 : 0 ≤ 400 * K - 80 - 32000 * ζ ^ 2 := by linarith
        have hnn := mul_nonneg hpos1 (sq_nonneg ζ)
        linarith
      have hcoef : G / (4 * K₁) ≤ (5 / 16 + 7 * ζ) / K := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have h1 : (G / 4) * (1 + 400 * ζ ^ 2) ≤ 5 / 16 + 7 * ζ := by
          have hmul := mul_le_mul_of_nonneg_right hG4 (by positivity : 0 ≤ 1 + 400 * ζ ^ 2)
          have hexp : (5 / 16 + ζ) * (1 + 400 * ζ ^ 2) = 5 / 16 + ζ + 125 * ζ ^ 2 + 400 * ζ ^ 3 := by ring
          linarith
        have h2 : (G / 4) * K ≤ (G / 4) * (K₁ * (1 + 400 * ζ ^ 2)) :=
          mul_le_mul_of_nonneg_left hK1_inv (by positivity)
        have h3 : (G / 4) * (K₁ * (1 + 400 * ζ ^ 2)) = K₁ * ((G / 4) * (1 + 400 * ζ ^ 2)) := by ring
        have h4 : K₁ * ((G / 4) * (1 + 400 * ζ ^ 2)) ≤ K₁ * (5 / 16 + 7 * ζ) :=
          mul_le_mul_of_nonneg_left h1 hK1_pos.le
        linarith
      have hfin : aS ^ 2 * G / (4 * K₁) ≤ (5 / 16 + 7 * ζ) * aS ^ 2 / K := by
        have h1 : aS ^ 2 * (G / (4 * K₁)) ≤ aS ^ 2 * ((5 / 16 + 7 * ζ) / K) :=
          mul_le_mul_of_nonneg_left hcoef (sq_nonneg aS)
        have h2 : aS ^ 2 * (G / (4 * K₁)) = aS ^ 2 * G / (4 * K₁) := by ring
        have h3 : aS ^ 2 * ((5 / 16 + 7 * ζ) / K) = (5 / 16 + 7 * ζ) * aS ^ 2 / K := by ring
        linarith
      linarith
    · -- Case B: `zS < ζ` — use `zS + hS ≤ 2 ζ` in Lemma 7.3
      have hη_ge : (g0 / (8 * ζ)) * hS ^ 2 ≤ η := by
        rcases eq_or_lt_of_le hh0 with hh0' | hhpos
        · rw [← hh0']; norm_num; exact hηpos.le
        · have h1 : (g0 / 4) * hS ^ 2 / (2 * ζ) ≤ (g0 / 4) * hS ^ 2 / (zS + hS) :=
            div_le_div_of_nonneg_left (by have := g0_pos; positivity) (by linarith) (by linarith)
          have h2 : (g0 / 4) * hS ^ 2 / (2 * ζ) = (g0 / (8 * ζ)) * hS ^ 2 := by ring
          linarith
      have hquad : aS * hS - K₁ * η ≤ 2 * ζ * aS ^ 2 / (K₁ * g0) := by
        have h1 : K₁ * ((g0 / (8 * ζ)) * hS ^ 2) ≤ K₁ * η :=
          mul_le_mul_of_nonneg_left hη_ge hK1_pos.le
        have hid : 2 * ζ * aS ^ 2 / (K₁ * g0) - (aS * hS - K₁ * ((g0 / (8 * ζ)) * hS ^ 2)) =
            (K₁ * g0 / (8 * ζ)) * (hS - 4 * ζ * aS / (K₁ * g0)) ^ 2 := by
          have hK10 : K₁ ≠ 0 := hK1_pos.ne'
          have hg00 : g0 ≠ 0 := g0_pos.ne'
          have hζ0 : ζ ≠ 0 := hζpos.ne'
          field_simp; ring
        have hnn : 0 ≤ (K₁ * g0 / (8 * ζ)) * (hS - 4 * ζ * aS / (K₁ * g0)) ^ 2 := by
          have := g0_pos; positivity
        linarith
      have hcoef : 2 * ζ / (K₁ * g0) ≤ (5 / 16 + 7 * ζ) / K := by
        rw [div_le_div_iff₀ (mul_pos hK1_pos g0_pos) (by linarith)]
        have hg0lo : 64 / 100 ≤ g0 := by linarith [g0_bounds.1]
        have h1a : 2 * K ≤ 7 * (K₁ * g0) := by
          have hkg : (K / 2) * (64 / 100) ≤ K₁ * g0 :=
            mul_le_mul hK1_ge hg0lo (by norm_num) hK1_pos.le
          linarith
        have h1 : 2 * ζ * K ≤ 7 * ζ * (K₁ * g0) := by
          have := mul_le_mul_of_nonneg_left h1a hζpos.le; linarith
        have h2 : 0 ≤ (5 / 16 : ℝ) * (K₁ * g0) := by have := g0_pos; positivity
        linarith
      have hfin : 2 * ζ * aS ^ 2 / (K₁ * g0) ≤ (5 / 16 + 7 * ζ) * aS ^ 2 / K := by
        have h1 : aS ^ 2 * (2 * ζ / (K₁ * g0)) ≤ aS ^ 2 * ((5 / 16 + 7 * ζ) / K) :=
          mul_le_mul_of_nonneg_left hcoef (sq_nonneg aS)
        have h2 : aS ^ 2 * (2 * ζ / (K₁ * g0)) = 2 * ζ * aS ^ 2 / (K₁ * g0) := by ring
        have h3 : aS ^ 2 * ((5 / 16 + 7 * ζ) / K) = (5 / 16 + 7 * ζ) * aS ^ 2 / K := by ring
        linarith
      linarith

/-- **Proposition 7.8, first bound**: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
`(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K` (Theorem 8.3 / `(H14)`), there exist absolute
`δ₀ > 0` and `C > 0` (witnesses `10⁻⁶`, `112`) such that uniformly in `K` and the format,
`log₂ U_K(n) / W ≤ Kb + (5 + C δ^{1/4}) δ² / Kb` (`Kb = 1/2 - δ`) for `0 < δ ≤ δ₀`. -/
theorem prop78_balanced :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) → H_zhou K →
        ∀ (k : ℕ), 2 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) → 0 < formatWeight n →
          let δ := balance (formatWeights n)
          let Kb := 1 / 2 - δ
          0 < δ → δ ≤ δ₀ →
            Real.logb 2 (formatSup K n) / formatWeight n ≤
              Kb + (5 + C * δ ^ (1 / 4 : ℝ)) * δ ^ 2 / Kb := by
  refine ⟨1 / 1000000, 112, by norm_num, by norm_num, ?_⟩
  intro K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri hzhou k hk n hn hW δ Kb hδpos hδle
  have : NeZero k := ⟨by omega⟩
  have hKb : 2 / 5 ≤ Kb := by dsimp only [Kb, δ]; linarith
  set B : ℝ := Kb + (5 + 112 * δ ^ (1 / 4 : ℝ)) * δ ^ 2 / Kb
  have hinf : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y), IsHadamard Y →
      ∀ x : Fin k → Y, (∀ i j, dist (x i) (x j) ≤ 1) →
      (∀ i j l, δ3 P ![x i, x j, x l] ≤ 1) →
      (∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
        ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) →
      ∃ y : Y, ∑ i, formatWeights n i * dist (x i) y ≤ B := by
    intro Y _ P hHad x hd1 hδ3 hqm
    obtain ⟨y, hy⟩ := balanced_infH_asymp hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
      x (formatWeights n) (formatWeights_nonneg hn hW) (formatWeights_sum hW) hδpos hδle hd1 hδ3 hqm
    refine ⟨y, ?_⟩
    rcases hy with h1 | ⟨i, hi, h2⟩
    · have h1' : ∑ i, formatWeights n i * dist (x i) y ≤ Kb := h1
      have : 0 ≤ (5 + 112 * δ ^ (1 / 4 : ℝ)) * δ ^ 2 / Kb := by
        have : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδpos.le _
        positivity
      linarith
    · have hi' : formatWeights n i < 4 * δ := hi
      have h2' : ∑ i', formatWeights n i' * dist (x i') y ≤
          Kb + (5 / 16 + 7 * δ ^ (1 / 4 : ℝ)) * formatWeights n i ^ 2 / Kb := h2
      have hai0 : 0 ≤ formatWeights n i := formatWeights_nonneg hn hW i
      have hsq : formatWeights n i ^ 2 ≤ 16 * δ ^ 2 := by nlinarith
      have hposc : 0 ≤ 5 / 16 + 7 * δ ^ (1 / 4 : ℝ) := by
        have : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδpos.le _
        positivity
      have hstep : (5 / 16 + 7 * δ ^ (1 / 4 : ℝ)) * formatWeights n i ^ 2 / Kb ≤
          (5 + 112 * δ ^ (1 / 4 : ℝ)) * δ ^ 2 / Kb := by
        have h1 : (5 / 16 + 7 * δ ^ (1 / 4 : ℝ)) * formatWeights n i ^ 2 ≤
            (5 / 16 + 7 * δ ^ (1 / 4 : ℝ)) * (16 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hposc
        have h2 : (5 / 16 + 7 * δ ^ (1 / 4 : ℝ)) * (16 * δ ^ 2) =
            (5 + 112 * δ ^ (1 / 4 : ℝ)) * δ ^ 2 := by ring
        rw [h2] at h1
        exact div_le_div_of_nonneg_right h1 (by linarith)
      linarith
  have hTbound : ∀ T : Tensor K (Fin k), (∀ i, Fintype.card (T.idx i) ≤ n i) →
      T.asymptoticRank ≤ (2 : ℝ) ^ (formatWeight n * B) :=
    fun T hT => asymptoticRank_le_of_infH hcalc hgeod hcat hzhou hk hW hinf T hT
  have hbdd : BddAbove {r : ℝ | ∃ c : ((i : Fin k) → Fin (n i)) → K,
      r = (Tensor.ofArray n c).asymptoticRank} := by
    refine ⟨(2 : ℝ) ^ (formatWeight n * B), ?_⟩
    rintro _ ⟨c, rfl⟩
    exact hTbound _ (fun i => by show Fintype.card (Fin (n i)) ≤ n i; rw [Fintype.card_fin])
  have hne : {r : ℝ | ∃ c : ((i : Fin k) → Fin (n i)) → K,
      r = (Tensor.ofArray n c).asymptoticRank}.Nonempty := ⟨_, fun _ => 0, rfl⟩
  have hU_le : formatSup K n ≤ (2 : ℝ) ^ (formatWeight n * B) :=
    csSup_le hne (by rintro _ ⟨c, rfl⟩; exact hTbound _ (fun i => by show Fintype.card (Fin (n i)) ≤ n i; rw [Fintype.card_fin]))
  have hU_pos : 0 < formatSup K n := lt_of_lt_of_le zero_lt_one (one_le_formatSup_of_bdd hn hbdd)
  rw [div_le_iff₀ hW]
  calc Real.logb 2 (formatSup K n)
      ≤ Real.logb 2 ((2 : ℝ) ^ (formatWeight n * B)) :=
        Real.logb_le_logb_of_le (by norm_num) hU_pos hU_le
    _ = formatWeight n * B := Real.logb_rpow (by norm_num) (by norm_num)
    _ = B * formatWeight n := mul_comm _ _

/-- **Proposition 7.8, second bound**: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
`(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K` (Theorem 8.3 / `(H14)`), there exist absolute
`m₀` and `C > 0` (witnesses `500000`, `7`) such that uniformly in `K`,
`σ_{2m+1}(K) ≤ m + (5/16 + C m^{-1/4}) / m` for `m ≥ m₀`. -/
theorem prop78_oddcubic :
    ∃ (m₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) → H_zhou K →
        ∀ m : ℕ, m₀ ≤ m →
          oddCubicExp K m ≤ (m : ℝ) + (5 / 16 + C * (m : ℝ) ^ (-(1 / 4 : ℝ))) / (m : ℝ) := by
  refine ⟨500000, 7, by norm_num, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri hzhou m hm => ?_⟩
  set k : ℕ := 2 * m + 1 with hkdef
  have : NeZero k := ⟨by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  set a : Fin k → ℝ := fun _ => (1 : ℝ) / (k : ℝ) with hadef
  have hδeq : balance a = 1 / (2 * (k : ℝ)) := balance_uniform_odd m
  have hδpos : 0 < balance a := by rw [hδeq]; positivity
  have hδle : balance a ≤ 1 / 1000000 := by
    rw [hδeq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (500000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk' : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    linarith
  have hKeq : 1 / 2 - balance a = (m : ℝ) / (k : ℝ) := by
    rw [hδeq]
    have hk' : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    field_simp; linarith
  have ha_sum : ∑ i : Fin k, a i = 1 := by
    rw [hadef, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  have hδ_le_m : balance a ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [hδeq, Real.rpow_neg hmpos.le, ← Real.inv_rpow hmpos.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [one_div, inv_le_inv₀ (by positivity) hmpos]
    have hk' : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    linarith
  set B : ℝ := (m : ℝ) / (k : ℝ) + (5 / 16 + 7 * (m : ℝ) ^ (-(1 / 4 : ℝ))) * (1 / (k : ℝ)) ^ 2 / ((m : ℝ) / (k : ℝ))
  have hB_eq : (k : ℝ) * B = (m : ℝ) + (5 / 16 + 7 * (m : ℝ) ^ (-(1 / 4 : ℝ))) / (m : ℝ) := by
    dsimp only [B]; field_simp
  have hall : ∀ (n : ℕ), 2 ≤ n → ∀ (d : Fin k → ℕ), (∀ i, d i ≤ n) →
      ∀ c : ((i : Fin k) → Fin (d i)) → K, (Tensor.ofArray d c).Nonzero →
        Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank ≤
          (m : ℝ) + (5 / 16 + 7 * (m : ℝ) ^ (-(1 / 4 : ℝ))) / (m : ℝ) := by
    intro n hn d hd c hnz
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    set nvec : Fin k → ℕ := fun _ => n
    have hW : formatWeight nvec = (k : ℝ) * Real.logb 2 (n : ℝ) := by
      unfold formatWeight; dsimp only [nvec]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hWpos : 0 < formatWeight nvec := by rw [hW]; positivity
    have hfw : formatWeights nvec = a := by
      funext i; unfold formatWeights; rw [hW]; dsimp only [nvec, a]; field_simp
    have hinf : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y), IsHadamard Y →
        ∀ x : Fin k → Y, (∀ i j, dist (x i) (x j) ≤ 1) →
        (∀ i j l, δ3 P ![x i, x j, x l] ≤ 1) →
        (∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
          ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) →
        ∃ y : Y, ∑ i, formatWeights nvec i * dist (x i) y ≤ B := by
      intro Y _ P hHad x hd1 hδ3 hqm
      rw [hfw]
      obtain ⟨y, hy⟩ := balanced_infH_asymp hcalc hcalcK hlim hfield hgeod hcat hpatch htri P
        hHad x a (fun _ => by positivity) ha_sum hδpos hδle hd1 hδ3 hqm
      refine ⟨y, ?_⟩
      rcases hy with h1 | ⟨i, -, h2⟩
      · rw [hKeq] at h1
        have : 0 ≤ (5 / 16 + 7 * (m : ℝ) ^ (-(1 / 4 : ℝ))) * (1 / (k : ℝ)) ^ 2 / ((m : ℝ) / (k : ℝ)) := by
          have : 0 ≤ (m : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hmpos.le _
          positivity
        dsimp only [B]; linarith
      · rw [hKeq] at h2
        have hai : a i = 1 / (k : ℝ) := rfl
        rw [hai] at h2
        have hstep : (5 / 16 + 7 * balance a ^ (1 / 4 : ℝ)) * (1 / (k : ℝ)) ^ 2 / ((m : ℝ) / (k : ℝ)) ≤
            (5 / 16 + 7 * (m : ℝ) ^ (-(1 / 4 : ℝ))) * (1 / (k : ℝ)) ^ 2 / ((m : ℝ) / (k : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity)
        dsimp only [B]; linarith
    have hark := asymptoticRank_le_of_infH hcalc hgeod hcat hzhou hk2 hWpos hinf
      (Tensor.ofArray d c) (fun i => by show Fintype.card (Fin (d i)) ≤ n; rw [Fintype.card_fin]; exact hd i)
    have hpos : 0 < (Tensor.ofArray d c).asymptoticRank :=
      lt_of_lt_of_le zero_lt_one (one_le_asymptoticRank hnz)
    have hlog2 : Real.logb 2 (Tensor.ofArray d c).asymptoticRank ≤ formatWeight nvec * B := by
      calc Real.logb 2 (Tensor.ofArray d c).asymptoticRank
          ≤ Real.logb 2 ((2 : ℝ) ^ (formatWeight nvec * B)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hark
        _ = formatWeight nvec * B := Real.logb_rpow (by norm_num) (by norm_num)
    rw [logb_change_base hn1, div_le_iff₀ hlogn]
    rw [hW] at hlog2
    have : (k : ℝ) * Real.logb 2 (n : ℝ) * B =
        ((m : ℝ) + (5 / 16 + 7 * (m : ℝ) ^ (-(1 / 4 : ℝ))) / (m : ℝ)) * Real.logb 2 (n : ℝ) := by
      rw [← hB_eq]; ring
    linarith
  have hne : {r : ℝ | ∃ (n : ℕ), 2 ≤ n ∧ ∃ (d : Fin k → ℕ), (∀ i, d i ≤ n) ∧
      ∃ c : ((i : Fin k) → Fin (d i)) → K, (Tensor.ofArray d c).Nonzero ∧
        r = Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank}.Nonempty := by
    obtain ⟨c, hnz⟩ := exists_nonzero_ofArray K (n := fun _ : Fin k => 2) (fun _ => by omega)
    exact ⟨_, 2, le_rfl, fun _ => 2, fun _ => le_rfl, c, hnz, rfl⟩
  apply csSup_le hne
  rintro _ ⟨n, hn, d, hd, c, hnz, rfl⟩
  exact hall n hn d hd c hnz

/-- **Proposition 7.8, third bound (`e(ε) ≤ 1 + (5/16 + O(ε^{1/2})) ε²`)**: assuming `(H1)` (at `K`
and `AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)` and `(H10)` (without `H_zhou`),
there exist absolute `ε₀ > 0` and `C > 0` (witnesses `1/100`, `4`) such that uniformly in `K`, for
every `0 < ε ≤ ε₀`, every real `D ≥ 1`, and every 3-tensor `T` with local ranks at most `D, D, D^ε`,
`R̃(T) ≤ D^{1 + (5/16 + C √ε) ε²}` (this finite-`D` bound is strictly stronger than the `D^{e+o(1)}`
formulation of `e(ε)`). -/
theorem prop78_corner :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ D : ℝ, 1 ≤ D →
          ∀ T : Tensor K (Fin 3),
            (T.localRank 0 : ℝ) ≤ D → (T.localRank 1 : ℝ) ≤ D → (T.localRank 2 : ℝ) ≤ D ^ ε →
            T.asymptoticRank ≤ D ^ (1 + (5 / 16 + C * Real.sqrt ε) * ε ^ 2) := by
  refine ⟨1 / 100, 4, by norm_num, by norm_num, ?_⟩
  intro K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri ε hε0 hε1 D hD1 T hT0 hT1 hT2
  by_cases hT : T.Nonzero
  · obtain ⟨n, f, hn, hTle⟩ := exists_le_ofArray_localRank T
    set T' : Tensor K (Fin 3) := Tensor.ofArray n f
    have hT'nz : T'.Nonzero := by
      by_contra h0
      have hle0 : T' ≤ (Tensor.unit 0 : Tensor K (Fin 3)) := by
        refine ⟨fun _ _ => Fin.elim0, fun i => ?_⟩
        have : T'.coeff i = 0 := by by_contra hne; exact h0 ⟨i, hne⟩
        rw [this]; exact (Finset.sum_eq_zero fun g _ => Fin.elim0 (g 0)).symm
      have h1 : T.asymptoticRank ≤ (Tensor.unit 0 : Tensor K (Fin 3)).asymptoticRank :=
        asymptoticRank_mono (le_trans' hTle hle0)
      obtain ⟨⟨F, hF0⟩, -⟩ := strassenDuality K (Fin 3) (by simp) (Tensor.unit 0)
      dsimp only at hF0
      have h2 : (Tensor.unit 0 : Tensor K (Fin 3)).asymptoticRank = 0 := by
        rw [← hF0, F.map_unit' 0]; simp
      linarith [one_le_asymptoticRank hT]
    obtain ⟨⟨F, hFT'⟩, -⟩ := strassenDuality K (Fin 3) (by simp) T'
    obtain ⟨Q, _, PQ, π, -, hπd, hπp⟩ := hcalc.2.2.2 (Fin 3) F
    obtain ⟨Y, _, P, e, hYc, hYu, he, hep⟩ := hgeod.1 Q PQ
    have hHad : IsHadamard Y := ⟨hcat Y ⟨P⟩ hYc hYu.1, hYc⟩
    set x : Fin 3 → Y := fun i => e (π i)
    have hδ1 : δ3 P x = 1 := by
      have h1 := hep (Fin 3) (Tensor.unit 2) (unit2_nonzero K) π
      have h2 := hπp (Fin 3) (Tensor.unit 2) (unit2_nonzero K) id
      show P.price (Tensor.unit 2) (e ∘ π) = 1
      rw [h1, show π = π ∘ id from rfl, h2, SpectralPoint.priceAt, SpectralPoint.price,
        spectralPoint_group_id_eq]
      have hF2 : (F (Tensor.unit 2) : ℝ) = 2 := by have := F.map_unit' 2; exact_mod_cast this
      rw [hF2, Real.logb_self_eq_one one_lt_two]
    obtain ⟨p, hpseg, hpnear⟩ := exists_nearest_on_geodSeg hHad (x 0) (x 1) (x 2)
    set R₁ := dist p (x 0)
    set R₂ := dist p (x 1)
    set h := dist p (x 2)
    set d := dist (x 0) (x 1)
    have hd_eq : R₁ + R₂ = d := by have := dist_add_of_mem_geodSeg hpseg; rwa [dist_comm (x 0) p] at this
    have hd_le1 : d ≤ 1 := by rw [← hδ1]; exact Euclid.dist_le_delta3 P x 0 1
    -- core geometric bound `d + ε h ≤ 1 + (5/16 + 4 √ε) ε²`
    have hexp_le : d + ε * h ≤ 1 + (5 / 16 + 4 * Real.sqrt ε) * ε ^ 2 := by
      rcases le_or_gt (ε * h) (1 - d) with htriv | hgt
      · have : 0 ≤ (5 / 16 + 4 * Real.sqrt ε) * ε ^ 2 := by positivity
        linarith
      · have hhpos : 0 < h := by
          by_contra hle; have hh0 : h = 0 := le_antisymm (le_of_not_gt hle) dist_nonneg
          rw [hh0, mul_zero] at hgt; linarith
        have hqh := quadratic_height hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x hpseg hpnear
        have hqh1 : d + g0 * h ^ 2 / (d + 2 * h) ≤ 1 := by
          have h' := hqh.1.trans hqh.2; rwa [hδ1] at h'
        have hqh2 : d + (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ 1 := by
          have h' := hqh.2; rwa [hδ1] at h'
        -- `h ≤ 2 ε`
        have hh_le2ε : h ≤ 2 * ε := by
          have h1 : g0 * h ^ 2 / (d + 2 * h) < ε * h := by linarith
          have hden : 0 < d + 2 * h := by linarith [dist_nonneg (x := x 0) (y := x 1)]
          rw [div_lt_iff₀ hden] at h1
          have h2 : g0 * h < ε * (d + 2 * h) := by
            have h1' : h * (g0 * h) < h * (ε * (d + 2 * h)) := by linarith
            exact lt_of_mul_lt_mul_left h1' hhpos.le
          have hg0lo : 64 / 100 ≤ g0 := by linarith [g0_bounds.1]
          have h3 : (64 / 100 : ℝ) * h ≤ g0 * h := mul_le_mul_of_nonneg_right hg0lo hhpos.le
          have h4 : ε * d ≤ ε * 1 := mul_le_mul_of_nonneg_left hd_le1 hε0.le
          have h5 : 2 * ε * h ≤ 2 * (1 / 100) * h := mul_le_mul_of_nonneg_right (by linarith) hhpos.le
          linarith
        set ζ := Real.sqrt ε with hζdef
        have hζpos : 0 < ζ := Real.sqrt_pos.2 hε0
        have hζsq : ζ ^ 2 = ε := Real.sq_sqrt hε0.le
        have hζle : ζ ≤ 1 / 10 := by rw [hζdef, Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
        rcases le_or_gt ζ (min R₁ R₂) with hbig | hsmall
        · -- `min R₁ R₂ ≥ ζ > 0`: apply `quadratic_height_asymp` (`eq:qhinf`)
          have hR₁pos : 0 < R₁ := lt_of_lt_of_le hζpos (hbig.trans (min_le_left _ _))
          have hR₂pos : 0 < R₂ := lt_of_lt_of_le hζpos (hbig.trans (min_le_right _ _))
          have hqha := quadratic_height_asymp hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
            x hpseg hpnear hR₁pos hR₂pos
          rw [hδ1] at hqha
          have h2hR : 2 * h / min R₁ R₂ ≤ 4 * ζ := by
            have h1 : 2 * h / min R₁ R₂ ≤ 4 * ε / ζ := by
              calc 2 * h / min R₁ R₂ ≤ 4 * ε / min R₁ R₂ :=
                    div_le_div_of_nonneg_right (by linarith) (by positivity)
                _ ≤ 4 * ε / ζ := div_le_div_of_nonneg_left (by positivity) hζpos hbig
            have h2 : 4 * ε / ζ = 4 * ζ := by rw [← hζsq]; field_simp
            linarith
          have hS0 : 4 / (1 + 4 * ε) ≤ 1 / (R₁ + h) + 1 / (R₂ + h) := by
            have ham := am_hm_two (by linarith : 0 < R₁ + h) (by linarith : 0 < R₂ + h)
            rw [show R₁ + h + (R₂ + h) = d + 2 * h by linarith] at ham
            exact (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)).trans ham
          set G' : ℝ := (5 + 4 * ζ) * (1 + 4 * ε) / 4 with hG'def
          have hG'pos : 0 < G' := by positivity
          have h1d : h ^ 2 / G' ≤ 1 - d := by
            have h1 : h ^ 2 / (5 + 4 * ζ) ≤ h ^ 2 / (5 + 2 * h / min R₁ R₂) :=
              div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by linarith)
            have h2 : (h ^ 2 / (5 + 4 * ζ)) * (4 / (1 + 4 * ε)) ≤
                (h ^ 2 / (5 + 2 * h / min R₁ R₂)) * (1 / (R₁ + h) + 1 / (R₂ + h)) :=
              mul_le_mul h1 hS0 (by positivity) (by positivity)
            have h3 : (h ^ 2 / (5 + 4 * ζ)) * (4 / (1 + 4 * ε)) = h ^ 2 / G' := by
              rw [hG'def]; field_simp
            linarith
          have hquad : ε * h - (1 - d) ≤ ε ^ 2 * G' / 4 := by
            have hid : ε ^ 2 * G' / 4 - (ε * h - h ^ 2 / G') = (1 / G') * (h - ε * G' / 2) ^ 2 := by
              have hG'0 : G' ≠ 0 := hG'pos.ne'
              field_simp; ring
            have hnn : 0 ≤ (1 / G') * (h - ε * G' / 2) ^ 2 := by positivity
            linarith
          have hG'le : G' / 4 ≤ 5 / 16 + 4 * ζ := by
            have hζ2 : ζ ^ 2 ≤ ζ / 10 := by
              have := mul_le_mul_of_nonneg_left hζle hζpos.le; rw [← sq] at this; linarith
            have hζ3 : ζ ^ 3 ≤ ζ / 100 := by
              have h1 := mul_le_mul_of_nonneg_left hζ2 hζpos.le
              have h2 : ζ * ζ ^ 2 = ζ ^ 3 := by ring
              have h3 : ζ * (ζ / 10) = ζ ^ 2 / 10 := by ring
              linarith
            have hexp : G' / 4 = 5 / 16 + (4 * ζ + 20 * ζ ^ 2 + 16 * ζ ^ 3) / 16 := by
              rw [hG'def, ← hζsq]; ring
            rw [hexp]; linarith
          have hfin : ε ^ 2 * G' / 4 ≤ (5 / 16 + 4 * ζ) * ε ^ 2 := by
            have := mul_le_mul_of_nonneg_left hG'le (sq_nonneg ε)
            linarith
          linarith
        · -- `min R₁ R₂ < ζ`: Lemma 7.3 gives `1 - d ≥ (g₀ / (8 ζ)) h²`
          have hinv : 1 / (2 * ζ) ≤ 1 / (R₁ + h) + 1 / (R₂ + h) := by
            have hh_le_ζ : h ≤ ζ := by
              have h1 : 2 * ζ ^ 2 ≤ 2 * (ζ / 10) := by
                have := mul_le_mul_of_nonneg_left hζle hζpos.le; rw [← sq] at this; linarith
              rw [← hζsq] at hh_le2ε; linarith
            rcases le_total R₁ R₂ with hle | hge
            · have hR₁ : R₁ < ζ := by rwa [min_eq_left hle] at hsmall
              have h1 : 1 / (2 * ζ) ≤ 1 / (R₁ + h) :=
                one_div_le_one_div_of_le (by linarith [dist_nonneg (x := p) (y := x 0)]) (by linarith)
              have h2 : 0 ≤ 1 / (R₂ + h) := by
                have : 0 ≤ R₂ + h := by linarith [dist_nonneg (x := p) (y := x 1)]
                positivity
              linarith
            · have hR₂ : R₂ < ζ := by rwa [min_eq_right hge] at hsmall
              have h1 : 1 / (2 * ζ) ≤ 1 / (R₂ + h) :=
                one_div_le_one_div_of_le (by linarith [dist_nonneg (x := p) (y := x 1)]) (by linarith)
              have h2 : 0 ≤ 1 / (R₁ + h) := by
                have : 0 ≤ R₁ + h := by linarith [dist_nonneg (x := p) (y := x 0)]
                positivity
              linarith
          have h1d : (g0 / (8 * ζ)) * h ^ 2 ≤ 1 - d := by
            have h1 : (g0 / 4) * h ^ 2 * (1 / (2 * ζ)) ≤
                (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) :=
              mul_le_mul_of_nonneg_left hinv (by have := g0_pos; positivity)
            have h2 : (g0 / 4) * h ^ 2 * (1 / (2 * ζ)) = (g0 / (8 * ζ)) * h ^ 2 := by ring
            linarith
          have hquad : ε * h - (1 - d) ≤ 2 * ζ * ε ^ 2 / g0 := by
            have hid : 2 * ζ * ε ^ 2 / g0 - (ε * h - (g0 / (8 * ζ)) * h ^ 2) =
                (g0 / (8 * ζ)) * (h - 4 * ζ * ε / g0) ^ 2 := by
              have hg00 : g0 ≠ 0 := g0_pos.ne'
              have hζ0 : ζ ≠ 0 := hζpos.ne'
              field_simp; ring
            have hnn : 0 ≤ (g0 / (8 * ζ)) * (h - 4 * ζ * ε / g0) ^ 2 := by
              have := g0_pos; positivity
            linarith
          have h2g : 2 * ζ / g0 ≤ 5 / 16 + 4 * ζ := by
            have h1 : 2 / g0 < 31 / 10 := two_div_g0_lt
            have h2 : 2 * ζ / g0 = (2 / g0) * ζ := by ring
            have h3 : (2 / g0) * ζ ≤ (31 / 10) * ζ := mul_le_mul_of_nonneg_right h1.le hζpos.le
            rw [h2]; linarith
          have hfin : 2 * ζ * ε ^ 2 / g0 ≤ (5 / 16 + 4 * ζ) * ε ^ 2 := by
            have h1 : (2 * ζ / g0) * ε ^ 2 ≤ (5 / 16 + 4 * ζ) * ε ^ 2 :=
              mul_le_mul_of_nonneg_right h2g (sq_nonneg ε)
            have h2 : (2 * ζ / g0) * ε ^ 2 = 2 * ζ * ε ^ 2 / g0 := by ring
            linarith
          linarith
    -- moving indices of `T'` from `p` to `x`
    have hlogT' : Real.logb 2 (F T' : ℝ) ≤ (d + ε * h) * Real.logb 2 D := by
      have hpm := price_move_le hcalc.2.1 P T' hT'nz x (fun _ => p)
      have hsite : P.price T' (fun _ => p) = 0 := P.price_site (Fin 3) T' (fun _ => p) hT'nz (fun _ _ => rfl)
      have hpx : P.price T' x = Real.logb 2 (F T' : ℝ) := by
        have h1 := hep (Fin 3) T' hT'nz π
        have h2 := hπp (Fin 3) T' hT'nz id
        show P.price T' (e ∘ π) = _
        rw [h1, show π = π ∘ id from rfl, h2, SpectralPoint.priceAt, SpectralPoint.price,
          spectralPoint_group_id_eq]
      rw [hsite, sub_zero, hpx] at hpm
      have h1 := (le_abs_self _).trans hpm
      rw [Fin.sum_univ_three] at h1
      have hcard_pos : ∀ j : Fin 3, (0 : ℝ) < (Fintype.card (T'.idx j) : ℝ) := fun j => by
        obtain ⟨g, -⟩ := hT'nz; exact_mod_cast Fintype.card_pos_iff.2 ⟨g j⟩
      have hlogD : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD1
      have hl0 : Real.logb 2 (Fintype.card (T'.idx 0) : ℝ) ≤ Real.logb 2 D :=
        Real.logb_le_logb_of_le (by norm_num) (hcard_pos 0)
          ((by exact_mod_cast (by simpa [T', Tensor.ofArray] using hn 0) : (Fintype.card (T'.idx 0) : ℝ) ≤ (T.localRank 0 : ℝ)).trans hT0)
      have hl1 : Real.logb 2 (Fintype.card (T'.idx 1) : ℝ) ≤ Real.logb 2 D :=
        Real.logb_le_logb_of_le (by norm_num) (hcard_pos 1)
          ((by exact_mod_cast (by simpa [T', Tensor.ofArray] using hn 1) : (Fintype.card (T'.idx 1) : ℝ) ≤ (T.localRank 1 : ℝ)).trans hT1)
      have hl2 : Real.logb 2 (Fintype.card (T'.idx 2) : ℝ) ≤ ε * Real.logb 2 D := by
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (hcard_pos 2)
          ((by exact_mod_cast (by simpa [T', Tensor.ofArray] using hn 2) : (Fintype.card (T'.idx 2) : ℝ) ≤ (T.localRank 2 : ℝ)).trans hT2)
        have hlogpow : Real.logb 2 (D ^ ε) = ε * Real.logb 2 D := by
          unfold Real.logb; rw [Real.log_rpow (by linarith), mul_div_assoc]
        rwa [hlogpow] at hle
      have hm0 := mul_le_mul_of_nonneg_left hl0 (dist_nonneg (x := p) (y := x 0))
      have hm1 := mul_le_mul_of_nonneg_left hl1 (dist_nonneg (x := p) (y := x 1))
      have hm2 := mul_le_mul_of_nonneg_left hl2 (dist_nonneg (x := p) (y := x 2))
      rw [dist_comm (x 0) p, dist_comm (x 1) p, dist_comm (x 2) p] at h1
      have hlin : (d + ε * h) * Real.logb 2 D =
          R₁ * Real.logb 2 D + R₂ * Real.logb 2 D + h * (ε * Real.logb 2 D) := by
        rw [← hd_eq]; ring
      linarith
    have hlogD0 : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD1
    have hlog_fin : Real.logb 2 T'.asymptoticRank ≤
        (1 + (5 / 16 + 4 * Real.sqrt ε) * ε ^ 2) * Real.logb 2 D := by
      dsimp only at hFT'
      rw [← hFT']
      exact hlogT'.trans (mul_le_mul_of_nonneg_right hexp_le hlogD0)
    have hT'pos : 0 < T'.asymptoticRank := lt_of_lt_of_le zero_lt_one (one_le_asymptoticRank hT'nz)
    calc T.asymptoticRank ≤ T'.asymptoticRank := asymptoticRank_mono hTle
      _ = (2 : ℝ) ^ Real.logb 2 T'.asymptoticRank :=
          (Real.rpow_logb (by norm_num) (by norm_num) hT'pos).symm
      _ ≤ (2 : ℝ) ^ ((1 + (5 / 16 + 4 * Real.sqrt ε) * ε ^ 2) * Real.logb 2 D) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_fin
      _ = ((2 : ℝ) ^ Real.logb 2 D) ^ (1 + (5 / 16 + 4 * Real.sqrt ε) * ε ^ 2) := by
          rw [mul_comm, Real.rpow_mul (by norm_num)]
      _ = D ^ (1 + (5 / 16 + 4 * Real.sqrt ε) * ε ^ 2) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  · -- zero tensor has asymptotic rank `0`
    have h0 : T.asymptoticRank = 0 := by
      have hle : T ≤ (Tensor.unit 0 : Tensor K (Fin 3)) := by
        refine ⟨fun _ _ => Fin.elim0, fun i => ?_⟩
        have hTi : T.coeff i = 0 := by by_contra hne; exact hT ⟨i, hne⟩
        rw [hTi]; exact (Finset.sum_eq_zero fun g _ => Fin.elim0 (g 0)).symm
      have h1 := asymptoticRank_mono hle
      obtain ⟨⟨F, hF0⟩, -⟩ := strassenDuality K (Fin 3) (by simp) (Tensor.unit 0)
      dsimp only at hF0
      have h2 : (Tensor.unit 0 : Tensor K (Fin 3)).asymptoticRank = 0 := by
        rw [← hF0, F.map_unit' 0]; simp
      exact le_antisymm (h1.trans h2.le) (asymptoticRank_nonneg T)
    rw [h0]; exact Real.rpow_nonneg (by linarith) _

/-! ### Remark 7.9: explicit threshold `m₀ = 6279` and uniform bound `m + 2691 / m` -/

/-- Exact arithmetic check for Remark 7.9: `η_max(m) = (4m+1)/(2m+1)² ≤ (4·6279+1)/(2·6279+1)²`
for `m ≥ 6279`. -/
theorem eta_max_le_6279 {m : ℕ} (hm : 6279 ≤ m) :
    (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 ≤ 25117 / (12559 : ℝ) ^ 2 := by
  have hm' : (6279 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := (m : ℝ) - 6279
  have hu : 0 ≤ u := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hid : 25117 * (2 * (m : ℝ) + 1) ^ 2 - (4 * (m : ℝ) + 1) * (12559 : ℝ) ^ 2 =
      u * (100468 * u + 630863688) := by
    have : (m : ℝ) = 6279 + u := by linarith
    rw [this]; ring
  have hnn : 0 ≤ u * (100468 * u + 630863688) := by positivity
  linarith

/-- Exact arithmetic check for Remark 7.9: tight-site altitude bound `y² ≤ (38.9833)² η²` from
`liu_alt_explicit` for `m ≥ 6279`, `κ = 50`. -/
theorem tight_bound_6279 {Y : Type*} [MetricSpace Y] (hY : IsCAT0 Y) {A B z : Y}
    (hDlo : 1 / 2 ≤ dist A B) (hDhi : dist A B ≤ 1)
    (hpD : dist A z ≤ dist A B) (hqD : dist B z ≤ dist A B)
    (hηpos : 0 < 1 - dist A B) (hηle : 1 - dist A B ≤ 25117 / (12559 : ℝ) ^ 2)
    (hqm : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
      wA * wB * dist A B + wA * wX * dist A z + wB * wX * dist B z ≤
        (1 / 4) * (wA + wB + wX) ^ 2)
    (ht : min (dist A z) (dist B z) ≤ 50 * (1 - dist A B)) :
    dist A z ^ 2 - ((dist A B ^ 2 + dist A z ^ 2 - dist B z ^ 2) / (2 * dist A B)) ^ 2 ≤
      (389833 / 10000 : ℝ) ^ 2 * (1 - dist A B) ^ 2 := by
  set D := dist A B
  set η := 1 - D
  set t := min (dist A z) (dist B z)
  set b := 1 - (dist A z - dist B z) ^ 2 / D
  have hliu := liu_alt_explicit hY hDlo hDhi hpD hqD hqm
  have hps0 := hliu.2.2.1
  have hb_hi : b ≤ η + 4 * t := hliu.2.2.2.2.1.2
  have hy_exp := hliu.2.2.2.2.2.2
  rw [Real.sq_sqrt hps0] at hy_exp
  have hb_201 : b ≤ 201 * η := by linarith
  have hrt201 : Real.sqrt (η * b) ≤ (1417745 / 100000 : ℝ) * η := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have h1 : η * b ≤ η * (201 * η) := mul_le_mul_of_nonneg_left hb_201 hηpos.le
    nlinarith
  have hD_lo' : 1 - 25117 / (12559 : ℝ) ^ 2 ≤ D := by linarith
  have hD_pos' : (0 : ℝ) < 1 - 25117 / (12559 : ℝ) ^ 2 := by norm_num
  have ht0 : 0 ≤ t := le_min dist_nonneg dist_nonneg
  have hfac1 : η + Real.sqrt (η * b) ≤ (1 + 1417745 / 100000 : ℝ) * η := by linarith
  have hfac2 : 2 - η + Real.sqrt (η * b) ≤
      2 + (1417745 / 100000 - 1 : ℝ) * (25117 / (12559 : ℝ) ^ 2) := by
    have : (1417745 / 100000 - 1 : ℝ) * η ≤
        (1417745 / 100000 - 1 : ℝ) * (25117 / (12559 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hηle (by norm_num)
    linarith
  have h2η : 0 ≤ 2 - η + Real.sqrt (η * b) := by linarith [Real.sqrt_nonneg (η * b)]
  have hnum : t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) ≤
      (50 * η) * ((1 + 1417745 / 100000 : ℝ) * η) *
        (2 + (1417745 / 100000 - 1 : ℝ) * (25117 / (12559 : ℝ) ^ 2)) := by
    have h1 : t * (η + Real.sqrt (η * b)) ≤ (50 * η) * ((1 + 1417745 / 100000 : ℝ) * η) :=
      mul_le_mul ht hfac1 (by positivity) (by positivity)
    exact mul_le_mul h1 hfac2 h2η (by positivity)
  have hdiv : t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) / D ≤
      (50 * η) * ((1 + 1417745 / 100000 : ℝ) * η) *
        (2 + (1417745 / 100000 - 1 : ℝ) * (25117 / (12559 : ℝ) ^ 2)) /
        (1 - 25117 / (12559 : ℝ) ^ 2) := by
    calc t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) / D
        ≤ (50 * η) * ((1 + 1417745 / 100000 : ℝ) * η) *
            (2 + (1417745 / 100000 - 1 : ℝ) * (25117 / (12559 : ℝ) ^ 2)) / D :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD_pos' hD_lo'
  have hconst : (50 : ℝ) * (1 + 1417745 / 100000) *
      (2 + (1417745 / 100000 - 1) * (25117 / (12559 : ℝ) ^ 2)) /
      (1 - 25117 / (12559 : ℝ) ^ 2) ≤ (389833 / 10000 : ℝ) ^ 2 := by norm_num
  have hfin : (50 * η) * ((1 + 1417745 / 100000 : ℝ) * η) *
      (2 + (1417745 / 100000 - 1 : ℝ) * (25117 / (12559 : ℝ) ^ 2)) /
      (1 - 25117 / (12559 : ℝ) ^ 2) ≤ (389833 / 10000 : ℝ) ^ 2 * η ^ 2 := by
    have heq : (50 * η) * ((1 + 1417745 / 100000 : ℝ) * η) *
        (2 + (1417745 / 100000 - 1 : ℝ) * (25117 / (12559 : ℝ) ^ 2)) /
        (1 - 25117 / (12559 : ℝ) ^ 2) =
        ((50 : ℝ) * (1 + 1417745 / 100000) *
          (2 + (1417745 / 100000 - 1) * (25117 / (12559 : ℝ) ^ 2)) /
          (1 - 25117 / (12559 : ℝ) ^ 2)) * η ^ 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hconst (sq_nonneg η)
  linarith

/-- Exact arithmetic check for Remark 7.9: `50 + C₃ √(2 k) ≤ m` for every `m ≥ 6279`. -/
theorem case1_6279 {m : ℕ} (hm : 6279 ≤ m) :
    50 + (389833 / 10000 : ℝ) * Real.sqrt (2 * (2 * (m : ℝ) + 1)) ≤ (m : ℝ) := by
  have hm' : (6279 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := (m : ℝ) - 6279
  have hu : 0 ≤ u := by linarith
  have hsq : ((389833 / 10000 : ℝ) * Real.sqrt (2 * (2 * (m : ℝ) + 1))) ^ 2 ≤ ((m : ℝ) - 50) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hid : ((m : ℝ) - 50) ^ 2 - (389833 / 10000 : ℝ) ^ 2 * (2 * (2 * (m : ℝ) + 1)) =
        31433735082049 / 50000000 + 159480232111 / 25000000 * u + u ^ 2 := by
      have : (m : ℝ) = 6279 + u := by linarith
      rw [this]; ring
    have hnn : 0 ≤ 31433735082049 / 50000000 + 159480232111 / 25000000 * u + u ^ 2 := by positivity
    linarith
  have hle := le_of_sq_le_sq' (by linarith) hsq
  linarith

/-- Exact arithmetic check for Remark 7.9: `(50 + C₃ √(k/2)) (4m+1) ≤ 2 m²` for every `m ≥ 6279`. -/
theorem c0_le_6279 {m : ℕ} (hm : 6279 ≤ m) :
    (50 + (389833 / 10000 : ℝ) * Real.sqrt ((2 * (m : ℝ) + 1) / 2)) * (4 * (m : ℝ) + 1) ≤
      2 * (m : ℝ) ^ 2 := by
  have hm' : (6279 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := (m : ℝ) - 6279
  have hu : 0 ≤ u := by linarith
  have hrhs0 : 0 ≤ 2 * (m : ℝ) ^ 2 - 50 * (4 * (m : ℝ) + 1) := by nlinarith
  have hsq : ((389833 / 10000 : ℝ) * Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (4 * (m : ℝ) + 1)) ^ 2 ≤
      (2 * (m : ℝ) ^ 2 - 50 * (4 * (m : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hid : (2 * (m : ℝ) ^ 2 - 50 * (4 * (m : ℝ) + 1)) ^ 2 -
        (389833 / 10000 : ℝ) ^ 2 * ((2 * (m : ℝ) + 1) / 2) * (4 * (m : ℝ) + 1) ^ 2 =
        163563623012499818761 / 200000000 + 99051290812295016411 / 100000000 * u +
        1478566706253509 / 3125000 * u ^ 2 + 470930232111 / 6250000 * u ^ 3 + 4 * u ^ 4 := by
      have : (m : ℝ) = 6279 + u := by linarith
      rw [this]; ring
    have hnn : 0 ≤ 163563623012499818761 / 200000000 + 99051290812295016411 / 100000000 * u +
        1478566706253509 / 3125000 * u ^ 2 + 470930232111 / 6250000 * u ^ 3 + 4 * u ^ 4 := by
      positivity
    linarith
  have hle := le_of_sq_le_sq' hrhs0 hsq
  linarith

/-- **Remark 7.9, first assertion (`m₀ = 6279`)**: assuming `(H1)` (at `K` and `AlgebraicClosure K`),
`(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K` (Theorem 8.3 / `(H14)`), Corollary 7.5's
upper bound `σ_{2m+1}(K) ≤ m + 2/(g₀ m) < m + 3.1/m` holds for every `m ≥ 6279`. -/
theorem rem79_m0_6279 (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K)) (hzhou : H_zhou K)
    (m : ℕ) (hm : 6279 ≤ m) :
    oddCubicExp K m ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) ∧
      (m : ℝ) + 2 / (g0 * (m : ℝ)) < (m : ℝ) + 31 / (10 * (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨?_, ?_⟩
  · set k : ℕ := 2 * m + 1 with hkdef
    have : NeZero k := ⟨by omega⟩
    have hk2 : 2 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_eq : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    set a : Fin k → ℝ := fun _ => (1 : ℝ) / (k : ℝ) with hadef
    have hδeq : balance a = 1 / (2 * (k : ℝ)) := balance_uniform_odd m
    have hδpos : 0 < balance a := by rw [hδeq]; positivity
    have hKeq : 1 / 2 - balance a = (m : ℝ) / (k : ℝ) := by rw [hδeq]; field_simp; linarith
    have ha_sum : ∑ i : Fin k, a i = 1 := by
      rw [hadef, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
    set C₃ : ℝ := 389833 / 10000 with hC₃def
    set μ : ℝ := C₃ * Real.sqrt ((k : ℝ) / 2) with hμdef
    have hC₃pos : 0 < C₃ := by rw [hC₃def]; norm_num
    have hμpos : 0 < μ := by positivity
    have h1_4K2 : 1 - 4 * (1 / 2 - balance a) ^ 2 = (4 * (m : ℝ) + 1) / (k : ℝ) ^ 2 := by
      rw [hKeq]; field_simp; rw [hk_eq]; ring
    have hDhalf : 1 / 2 ≤ 4 * (1 / 2 - balance a) ^ 2 := by
      rw [hKeq]; have hm' : (6279 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), hk_eq]; nlinarith
    have hCμ : C₃ ^ 2 / (2 * μ) = C₃ * Real.sqrt ((k : ℝ) / 2) / (k : ℝ) := by
      rw [hμdef]
      have hrt : Real.sqrt ((k : ℝ) / 2) ^ 2 = (k : ℝ) / 2 := Real.sq_sqrt (by positivity)
      have hrt0 : Real.sqrt ((k : ℝ) / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hC0 : C₃ ≠ 0 := hC₃pos.ne'
      field_simp; linarith
    have hrt2k : 2 * Real.sqrt ((k : ℝ) / 2) = Real.sqrt (2 * (k : ℝ)) := by
      rw [show 2 * (k : ℝ) = 2 ^ 2 * ((k : ℝ) / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hcase1_m := case1_6279 hm
    rw [← hk_eq, ← hC₃def, ← hrt2k] at hcase1_m
    have hcase1 : 2 * balance a * (50 + μ) ≤ (1 / 2 - balance a) - C₃ ^ 2 / (2 * μ) := by
      rw [hKeq, hδeq, hCμ, hμdef]
      have h1 : 2 * (1 / (2 * (k : ℝ))) * (50 + C₃ * Real.sqrt ((k : ℝ) / 2)) =
          (50 + C₃ * Real.sqrt ((k : ℝ) / 2)) / (k : ℝ) := by field_simp
      rw [h1, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hkpos.le
    have hK1_ge : (1 / 2 - balance a) / 2 ≤ (1 / 2 - balance a) - C₃ ^ 2 / (2 * μ) := by
      rw [hKeq, hCμ]
      have h1 : C₃ * Real.sqrt ((k : ℝ) / 2) ≤ (m : ℝ) / 2 := by linarith
      have h2 : C₃ * Real.sqrt ((k : ℝ) / 2) / (k : ℝ) ≤ ((m : ℝ) / 2) / (k : ℝ) :=
        div_le_div_of_nonneg_right h1 hkpos.le
      have h3 : ((m : ℝ) / 2) / (k : ℝ) = ((m : ℝ) / (k : ℝ)) / 2 := by ring
      linarith
    have hK1_pos : 0 < (1 / 2 - balance a) - C₃ ^ 2 / (2 * μ) := by
      have : 0 < (1 / 2 - balance a) / 2 := by rw [hKeq]; positivity
      linarith
    have hc0_le : ∀ η : ℝ, 0 < η → η < 1 - 4 * (1 / 2 - balance a) ^ 2 → (50 + μ) * η ≤ (1 - η) / 2 := by
      intro η hηpos hηlt
      rw [h1_4K2] at hηlt
      have hc0m := c0_le_6279 hm
      rw [← hk_eq, ← hC₃def] at hc0m
      have h1 : (50 + μ) * ((4 * (m : ℝ) + 1) / (k : ℝ) ^ 2) ≤
          (1 - (4 * (m : ℝ) + 1) / (k : ℝ) ^ 2) / 2 := by
        have hrhs : (1 - (4 * (m : ℝ) + 1) / (k : ℝ) ^ 2) / 2 = 2 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
          field_simp; rw [hk_eq]; ring
        rw [hrhs, mul_div_assoc']
        exact div_le_div_of_nonneg_right hc0m (by positivity)
      have h2 : (50 + μ) * η ≤ (50 + μ) * ((4 * (m : ℝ) + 1) / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hηlt.le (by positivity)
      linarith
    set B : ℝ := (m : ℝ) / (k : ℝ) + 2 * (1 / (k : ℝ)) ^ 2 / (((m : ℝ) / (k : ℝ)) * g0)
    have hB_eq : (k : ℝ) * B = (m : ℝ) + 2 / (g0 * (m : ℝ)) := by
      have hg00 : g0 ≠ 0 := g0_pos.ne'
      dsimp only [B]; field_simp
    have hall : ∀ (n : ℕ), 2 ≤ n → ∀ (d : Fin k → ℕ), (∀ i, d i ≤ n) →
        ∀ c : ((i : Fin k) → Fin (d i)) → K, (Tensor.ofArray d c).Nonzero →
          Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) := by
      intro n hn d hd c hnz
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlogn : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
      set nvec : Fin k → ℕ := fun _ => n
      have hW : formatWeight nvec = (k : ℝ) * Real.logb 2 (n : ℝ) := by
        unfold formatWeight; dsimp only [nvec]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hWpos : 0 < formatWeight nvec := by rw [hW]; positivity
      have hfw : formatWeights nvec = a := by
        funext i; unfold formatWeights; rw [hW]; dsimp only [nvec, a]; field_simp
      have hinf : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y), IsHadamard Y →
          ∀ x : Fin k → Y, (∀ i j, dist (x i) (x j) ≤ 1) →
          (∀ i j l, δ3 P ![x i, x j, x l] ≤ 1) →
          (∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
            ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) →
          ∃ y : Y, ∑ i, formatWeights nvec i * dist (x i) y ≤ B := by
        intro Y _ P hHad x hd1 hδ3 hqm
        rw [hfw]
        by_cases hex : ∃ y : Y, ∑ i, a i * dist (x i) y ≤ 1 / 2 - balance a
        · obtain ⟨y, hy⟩ := hex
          rw [hKeq] at hy
          refine ⟨y, ?_⟩
          have : 0 ≤ 2 * (1 / (k : ℝ)) ^ 2 / ((m : ℝ) / (k : ℝ) * g0) := by
            have := g0_pos; positivity
          linarith
        push Not at hex
        obtain ⟨y, D, η, zS, hS, aS, hDlo, hD1, hηeq, hηpos, hηlt, hzS_ge, hzS_half, hh0, hhz, ha2,
            ⟨iS, hiS⟩, hqh, -, hHy⟩ :=
          balanced_geo_master hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x a
            (fun _ => by positivity) ha_sum hδpos hd1 hδ3 hqm hex thirtytwo_div_g0_le hC₃pos hμpos
            hDhalf hc0_le hcase1
            (fun iA iB i hdiam hDlo' hηpos' hηlt' ht => by
              have hηle' : 1 - dist (x iA) (x iB) ≤ 25117 / (12559 : ℝ) ^ 2 := by
                rw [h1_4K2, hk_eq] at hηlt'
                exact hηlt'.le.trans (eta_max_le_6279 hm)
              exact tight_bound_6279 hHad.1 hDlo' (hd1 iA iB) (hdiam iA i) (hdiam iB i)
                hηpos' hηle' (fun wA wB wX hA hB hX => quad_mass_three hqm iA iB i hA hB hX) ht)
        refine ⟨y, ?_⟩
        have hlt := balanced_case2_lt4 hK1_pos hηpos
          (by linarith [mul_pos (by positivity : (0 : ℝ) < 50 + μ) hηpos])
          (by linarith) hh0 hhz ha2 hqh
        have hK1_le : aS ^ 2 / (((1 / 2 - balance a) - C₃ ^ 2 / (2 * μ)) * g0) ≤
            2 * aS ^ 2 / ((1 / 2 - balance a) * g0) := by
          have h1 : ((1 / 2 - balance a) / 2) * g0 ≤
              ((1 / 2 - balance a) - C₃ ^ 2 / (2 * μ)) * g0 :=
            mul_le_mul_of_nonneg_right hK1_ge g0_pos.le
          have h2 := div_le_div_of_nonneg_left (sq_nonneg aS)
            (mul_pos (by rw [hKeq]; positivity) g0_pos) h1
          have h3 : aS ^ 2 / ((1 / 2 - balance a) / 2 * g0) =
              2 * aS ^ 2 / ((1 / 2 - balance a) * g0) := by
            have hK0' : 1 / 2 - balance a ≠ 0 := by rw [hKeq]; positivity
            have hg00 : g0 ≠ 0 := g0_pos.ne'
            field_simp
          linarith
        have hHy' : (∑ i, a i * dist (x i) y) - (1 / 2 - balance a) ≤
            aS * hS - ((1 / 2 - balance a) - C₃ ^ 2 / (2 * μ)) * η - (aS - 2 * balance a) * zS := hHy
        have haS_eq : aS = 1 / (k : ℝ) := by rw [← hiS]
        rw [haS_eq, hKeq] at hK1_le
        rw [hKeq, haS_eq] at hHy' hlt
        dsimp only [B]; linarith
      have hark := asymptoticRank_le_of_infH hcalc hgeod hcat hzhou hk2 hWpos hinf
        (Tensor.ofArray d c) (fun i => by show Fintype.card (Fin (d i)) ≤ n; rw [Fintype.card_fin]; exact hd i)
      have hpos : 0 < (Tensor.ofArray d c).asymptoticRank :=
        lt_of_lt_of_le zero_lt_one (one_le_asymptoticRank hnz)
      have hlog2 : Real.logb 2 (Tensor.ofArray d c).asymptoticRank ≤ formatWeight nvec * B := by
        calc Real.logb 2 (Tensor.ofArray d c).asymptoticRank
            ≤ Real.logb 2 ((2 : ℝ) ^ (formatWeight nvec * B)) :=
              Real.logb_le_logb_of_le (by norm_num) hpos hark
          _ = formatWeight nvec * B := Real.logb_rpow (by norm_num) (by norm_num)
      rw [logb_change_base hn1, div_le_iff₀ hlogn]
      rw [hW] at hlog2
      have : (k : ℝ) * Real.logb 2 (n : ℝ) * B = ((m : ℝ) + 2 / (g0 * (m : ℝ))) * Real.logb 2 (n : ℝ) := by
        rw [← hB_eq]; ring
      linarith
    have hne : {r : ℝ | ∃ (n : ℕ), 2 ≤ n ∧ ∃ (d : Fin k → ℕ), (∀ i, d i ≤ n) ∧
        ∃ c : ((i : Fin k) → Fin (d i)) → K, (Tensor.ofArray d c).Nonzero ∧
          r = Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank}.Nonempty := by
      obtain ⟨c, hnz⟩ := exists_nonzero_ofArray K (n := fun _ : Fin k => 2) (fun _ => by omega)
      exact ⟨_, 2, le_rfl, fun _ => 2, fun _ => le_rfl, c, hnz, rfl⟩
    apply csSup_le hne
    rintro _ ⟨n, hn, d, hd, c, hnz, rfl⟩
    exact hall n hn d hd c hnz
  · have h1 : 2 / g0 < 31 / 10 := two_div_g0_lt
    have h2 : 2 / (g0 * (m : ℝ)) = (2 / g0) / (m : ℝ) := by ring
    have h3 : 31 / (10 * (m : ℝ)) = (31 / 10) / (m : ℝ) := by ring
    rw [h2, h3]
    linarith [div_lt_div_of_pos_right h1 hmpos]

/-- **Liu's first bound for odd cubical formats** ([Liu26, Theorem 4.1]):
`σ_{2m+1}(K) ≤ m + 3 / 7` for every `m ≥ 1` (used in Remark 7.9 for `1 ≤ m < 6279`). -/
def H_liu_odd_first (K : Type u) [Field K] : Prop :=
  ∀ m : ℕ, 1 ≤ m → oddCubicExp K m ≤ (m : ℝ) + 3 / 7

/-- **Remark 7.9, uniform bound**: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
`(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)`, `H_zhou K` (Theorem 8.3 / `(H14)`) and `H_liu_odd_first K`
([Liu26, Theorem 4.1]), `σ_{2m+1}(K) ≤ m + 2691 / m` for every `m ≥ 1`. -/
theorem rem79_uniform_2691 (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K)) (hzhou : H_zhou K)
    (hliu : H_liu_odd_first K) (m : ℕ) (hm : 1 ≤ m) :
    oddCubicExp K m ≤ (m : ℝ) + 2691 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rcases le_or_gt 6279 m with hge | hlt
  · have h := rem79_m0_6279 K hcalc hcalcK hlim hfield hgeod hcat hpatch htri hzhou m hge
    have h1 : 31 / (10 * (m : ℝ)) ≤ 2691 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hmpos]; linarith
    linarith [h.1, h.2]
  · have h := hliu m hm
    have hmle : (m : ℝ) ≤ 6279 := by exact_mod_cast hlt.le
    have h1 : (3 / 7 : ℝ) ≤ 2691 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hmpos]; linarith
    linarith

end CapsetPaper.PartI.QH
