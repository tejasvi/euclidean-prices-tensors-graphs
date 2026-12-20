import CapsetPaper.CompHyp.ConeCert
import CapsetPaper.Spectral.Space
import Mathlib.Topology.Order.IntermediateValue

/-!
# Constants and algebraic estimates for Lemma 7.3 (Quadratic Height Principle)

Source: Paper II v7 (`FINAL_8`), §7.5 (Lemma 7.3 and equation `eq:qhinf`).

* `qhPoly μ := 2 μ³ + 5 μ² - 2 μ - 1` has a unique root `mu0 ∈ (0, 1)`, with
  `0.59476 < mu0 < 0.59477`; `g0 := 1 - mu0² ∈ (0.64624, 0.64627)`.
* `max_cert_ge_g0`: `max (1 - c₁², 1 - c₂², (c₁ + c₂)² / (1 + c₁ + c₂)) ≥ g0` for `c₁, c₂ ∈ [0, 1]`.
* `max_cert_ge_asymp`: `max (1 - c₁², 1 - c₂², (c₁ + c₂)² / (1 + ϑ)) ≥ 4 / (5 + ϑ)` for `c₁, c₂ ∈ [0, 1]`
  and `ϑ ≥ 0`.
* `calW_sub_ge`: the elementary lower bound `calW R₁ R₂ h (-c) - (R₁ + R₂) ≥ (h² s² / 4) S₀`,
  `S₀ = 1/(R₁ + h) + 1/(R₂ + h)`.
* `dstar_sub_ge_tripod`: the tripod lower bound
  `D*(α) - (R₁ + R₂) ≥ (h² S₀ / 4) · γ² / (1 + h γ S₀ / 2)`, covering both positive and zero arms.
-/

namespace CapsetPaper.PartI.QH

open Set CapsetPaper.CompHyp.ConeCert

/-- The cubic `2 μ³ + 5 μ² - 2 μ - 1` defining `μ₀` in Lemma 7.3. -/
def qhPoly (μ : ℝ) : ℝ := 2 * μ ^ 3 + 5 * μ ^ 2 - 2 * μ - 1

theorem qhPoly_neg_le_half {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 2) : qhPoly μ < 0 := by
  have hfac : qhPoly μ = (μ - 1 / 2) * (2 * μ ^ 2 + 6 * μ + 1) - 1 / 2 := by
    unfold qhPoly; ring
  rw [hfac]
  have hp : 0 ≤ 2 * μ ^ 2 + 6 * μ + 1 := by nlinarith
  have hm : (μ - 1 / 2) * (2 * μ ^ 2 + 6 * μ + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp
  linarith

theorem qhPoly_strictMono_half {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) : qhPoly a < qhPoly b := by
  have hdiff : qhPoly b - qhPoly a = (b - a) * (2 * (a ^ 2 + a * b + b ^ 2) + 5 * (a + b) - 2) := by
    unfold qhPoly; ring
  have hpos : 0 < 2 * (a ^ 2 + a * b + b ^ 2) + 5 * (a + b) - 2 := by nlinarith
  have hprod : 0 < (b - a) * (2 * (a ^ 2 + a * b + b ^ 2) + 5 * (a + b) - 2) :=
    mul_pos (by linarith) hpos
  linarith

theorem qhPoly_lo_neg : qhPoly (59476 / 100000) < 0 := by
  unfold qhPoly; norm_num

theorem qhPoly_hi_pos : 0 < qhPoly (59477 / 100000) := by
  unfold qhPoly; norm_num

/-- `2 μ³ + 5 μ² - 2 μ - 1` has a unique root in `(0, 1)`. -/
theorem exists_unique_mu0 : ∃! μ : ℝ, μ ∈ Ioo (0 : ℝ) 1 ∧ qhPoly μ = 0 := by
  have hcont : ContinuousOn qhPoly (Icc (59476 / 100000 : ℝ) (59477 / 100000)) := by
    unfold qhPoly; fun_prop
  have hivt := intermediate_value_Icc (by norm_num : (59476 / 100000 : ℝ) ≤ 59477 / 100000) hcont
  obtain ⟨μ, hμI, hμ0⟩ := hivt ⟨qhPoly_lo_neg.le, qhPoly_hi_pos.le⟩
  refine ⟨μ, ⟨⟨by linarith [hμI.1], by linarith [hμI.2]⟩, hμ0⟩, ?_⟩
  rintro ν ⟨hνI, hν0⟩
  have hμh : 1 / 2 ≤ μ := by linarith [hμI.1]
  have hνh : 1 / 2 ≤ ν := by
    by_contra hlt
    have := qhPoly_neg_le_half hνI.1.le (le_of_not_ge hlt)
    linarith
  rcases lt_trichotomy ν μ with h | h | h
  · exfalso; have := qhPoly_strictMono_half hνh h; linarith
  · exact h
  · exfalso; have := qhPoly_strictMono_half hμh h; linarith

/-- The unique root `μ₀ = 0.59476…` of `2 μ³ + 5 μ² - 2 μ - 1` in `(0, 1)`. -/
noncomputable def mu0 : ℝ := Classical.choose exists_unique_mu0.exists

/-- The constant `g₀ = 1 - μ₀² = 0.64625…` of Lemma 7.3. -/
noncomputable def g0 : ℝ := 1 - mu0 ^ 2

theorem mu0_mem : mu0 ∈ Ioo (0 : ℝ) 1 := (Classical.choose_spec exists_unique_mu0.exists).1

theorem mu0_root : qhPoly mu0 = 0 := (Classical.choose_spec exists_unique_mu0.exists).2

theorem mu0_eq_of_root {μ : ℝ} (hI : μ ∈ Ioo (0 : ℝ) 1) (h0 : qhPoly μ = 0) : μ = mu0 :=
  exists_unique_mu0.unique ⟨hI, h0⟩ ⟨mu0_mem, mu0_root⟩

theorem mu0_bounds : 59476 / 100000 < mu0 ∧ mu0 < 59477 / 100000 := by
  have hhalf : 1 / 2 ≤ mu0 := by
    by_contra hlt
    have := qhPoly_neg_le_half mu0_mem.1.le (le_of_not_ge hlt)
    linarith [mu0_root]
  constructor
  · by_contra hle
    rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
    · have := qhPoly_lo_neg; rw [← heq] at this; linarith [mu0_root]
    · have := qhPoly_strictMono_half hhalf hlt; linarith [qhPoly_lo_neg, mu0_root]
  · by_contra hle
    rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
    · have := qhPoly_hi_pos; rw [heq] at this; linarith [mu0_root]
    · have := qhPoly_strictMono_half (by norm_num : (1 / 2 : ℝ) ≤ 59477 / 100000) hlt
      linarith [qhPoly_hi_pos, mu0_root]

theorem g0_bounds : 64624 / 100000 < g0 ∧ g0 < 64627 / 100000 := by
  obtain ⟨hlo, hhi⟩ := mu0_bounds
  unfold g0
  constructor <;> nlinarith

theorem g0_pos : 0 < g0 := by linarith [g0_bounds.1]

theorem g0_lt_one : g0 < 1 := by linarith [g0_bounds.2]

theorem two_div_g0_lt : 2 / g0 < 31 / 10 := by
  rw [div_lt_iff₀ g0_pos]
  linarith [g0_bounds.1]

theorem thirtytwo_div_g0_le : 32 / g0 ≤ 50 := by
  rw [div_le_iff₀ g0_pos]
  linarith [g0_bounds.1]

theorem g0_eq_frac : 4 * mu0 ^ 2 / (1 + 2 * mu0) = g0 := by
  have hd : 0 < 1 + 2 * mu0 := by linarith [mu0_mem.1]
  rw [div_eq_iff hd.ne']
  have hr : qhPoly mu0 = 0 := mu0_root
  unfold qhPoly at hr
  unfold g0
  linarith

/-! ### Combining the flat-sector and tripod certificates -/

theorem sq_div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 / (1 + a) ≤ b ^ 2 / (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : b ^ 2 * (1 + a) - a ^ 2 * (1 + b) = (b - a) * (a + b + a * b) := by ring
  have hnn : 0 ≤ (b - a) * (a + b + a * b) := mul_nonneg (by linarith) (by nlinarith)
  linarith

/-- Combining the certificates for Lemma 7.3: for `c₁, c₂ ∈ [0, 1]`,
`max(1 - c₁², 1 - c₂², (c₁ + c₂)² / (1 + c₁ + c₂)) ≥ g₀`. -/
theorem max_cert_ge_g0 {c₁ c₂ : ℝ} (h1 : c₁ ∈ Icc (0 : ℝ) 1) (h2 : c₂ ∈ Icc (0 : ℝ) 1) :
    g0 ≤ max (max (1 - c₁ ^ 2) (1 - c₂ ^ 2)) ((c₁ + c₂) ^ 2 / (1 + (c₁ + c₂))) := by
  set μ := min c₁ c₂ with hμdef
  have hμ0 : 0 ≤ μ := le_min h1.1 h2.1
  have hμs : 1 - μ ^ 2 ≤ max (1 - c₁ ^ 2) (1 - c₂ ^ 2) := by
    rcases le_total c₁ c₂ with hc | hc
    · rw [hμdef, min_eq_left hc]; exact le_max_left _ _
    · rw [hμdef, min_eq_right hc]; exact le_max_right _ _
  have h2μ : 2 * μ ≤ c₁ + c₂ := by linarith [min_le_left c₁ c₂, min_le_right c₁ c₂]
  rcases le_total μ mu0 with hle | hge
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ hμs
    unfold g0
    nlinarith [mu0_mem.1]
  · refine le_trans ?_ (le_max_right _ _)
    rw [← g0_eq_frac]
    calc 4 * mu0 ^ 2 / (1 + 2 * mu0) = (2 * mu0) ^ 2 / (1 + 2 * mu0) := by ring
      _ ≤ (c₁ + c₂) ^ 2 / (1 + (c₁ + c₂)) :=
          sq_div_one_add_mono (by linarith [mu0_mem.1]) (by linarith)

/-- Combining the certificates for `eq:qhinf`: for `c₁, c₂ ∈ [0, 1]` and `ϑ ≥ 0`,
`max(1 - c₁², 1 - c₂², (c₁ + c₂)² / (1 + ϑ)) ≥ 4 / (5 + ϑ)`. -/
theorem max_cert_ge_asymp {c₁ c₂ ϑ : ℝ} (h1 : c₁ ∈ Icc (0 : ℝ) 1) (h2 : c₂ ∈ Icc (0 : ℝ) 1)
    (hϑ : 0 ≤ ϑ) :
    4 / (5 + ϑ) ≤ max (max (1 - c₁ ^ 2) (1 - c₂ ^ 2)) ((c₁ + c₂) ^ 2 / (1 + ϑ)) := by
  set μ := min c₁ c₂ with hμdef
  have hμ0 : 0 ≤ μ := le_min h1.1 h2.1
  have hμs : 1 - μ ^ 2 ≤ max (1 - c₁ ^ 2) (1 - c₂ ^ 2) := by
    rcases le_total c₁ c₂ with hc | hc
    · rw [hμdef, min_eq_left hc]; exact le_max_left _ _
    · rw [hμdef, min_eq_right hc]; exact le_max_right _ _
  have h2μ : 2 * μ ≤ c₁ + c₂ := by linarith [min_le_left c₁ c₂, min_le_right c₁ c₂]
  have h1ϑ : 0 < 1 + ϑ := by linarith
  have h5ϑ : 0 < 5 + ϑ := by linarith
  rcases le_total (μ ^ 2) ((1 + ϑ) / (5 + ϑ)) with hle | hge
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ hμs
    have heq : 1 - (1 + ϑ) / (5 + ϑ) = 4 / (5 + ϑ) := by field_simp; ring
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hsq : 4 * μ ^ 2 ≤ (c₁ + c₂) ^ 2 := by nlinarith
    have h1' : 4 / (5 + ϑ) ≤ 4 * μ ^ 2 / (1 + ϑ) := by
      rw [div_le_div_iff₀ h5ϑ h1ϑ]
      rw [div_le_iff₀ h5ϑ] at hge
      linarith
    exact h1'.trans (div_le_div_of_nonneg_right hsq h1ϑ.le)

/-! ### Elementary estimates for the flat-sector and tripod parts -/

/-- For every real `X, Y` and `M > 0` with `X² + Y² ≤ M²`, `√(X² + Y²) - X ≥ Y² / (2M)`. -/
theorem sqrt_sub_ge_div {X Y M : ℝ} (hM : 0 < M) (hsq : X ^ 2 + Y ^ 2 ≤ M ^ 2) :
    Y ^ 2 / (2 * M) ≤ Real.sqrt (X ^ 2 + Y ^ 2) - X := by
  set R := Real.sqrt (X ^ 2 + Y ^ 2) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hRM : R ≤ M := by
    rw [hRdef]
    exact Real.sqrt_le_iff.2 ⟨hM.le, hsq⟩
  have hRX : 0 ≤ R - X := by
    have : X ≤ |X| := le_abs_self X
    have : |X| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, hRdef]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hkey : Y ^ 2 ≤ 2 * R * (R - X) := by
    have : 2 * R * (R - X) - Y ^ 2 = (R - X) ^ 2 := by nlinarith [hRsq]
    nlinarith [sq_nonneg (R - X)]
  have hkeyM : Y ^ 2 ≤ 2 * M * (R - X) :=
    hkey.trans (mul_le_mul_of_nonneg_right (by linarith) hRX)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
  linarith

/-- The elementary estimate for `W₂` (and `W₁`): for `c ∈ [0, 1]`, `c² + s² = 1`, `R₁, R₂ ≥ 0`, `h > 0`,
`calW R₁ R₂ h (-c) - (R₁ + R₂) ≥ (h² s² / 4) (1/(R₁ + h) + 1/(R₂ + h))`. -/
theorem calW_sub_ge {R₁ R₂ h c s : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hh : 0 < h)
    (hc0 : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) :
    (h ^ 2 * s ^ 2 / 4) * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ calW R₁ R₂ h (-c) - (R₁ + R₂) := by
  have h1id : R₁ ^ 2 + h ^ 2 + 2 * R₁ * h * (-c) = (R₁ - h * c) ^ 2 + (h * s) ^ 2 := by
    nlinarith [hcs]
  have h2id : R₂ ^ 2 + h ^ 2 - 2 * R₂ * h * (-c) = (R₂ + h * c) ^ 2 + (h * s) ^ 2 := by
    nlinarith [hcs]
  have h1le : (R₁ - h * c) ^ 2 + (h * s) ^ 2 ≤ (R₁ + h) ^ 2 := by
    rw [← h1id]; nlinarith [mul_nonneg (mul_nonneg hR₁ hh.le) hc0]
  have h2le : (R₂ + h * c) ^ 2 + (h * s) ^ 2 ≤ (R₂ + h) ^ 2 := by
    rw [← h2id]; nlinarith [mul_nonneg hR₂ hh.le]
  have hb1 := sqrt_sub_ge_div (by linarith : 0 < R₁ + h) h1le
  have hb2 := sqrt_sub_ge_div (by linarith : 0 < R₂ + h) h2le
  unfold calW
  rw [h1id, h2id]
  have halg : (h * s) ^ 2 / (2 * (R₁ + h)) + (h * s) ^ 2 / (2 * (R₂ + h)) =
      (h ^ 2 * s ^ 2 / 2) * (1 / (R₁ + h) + 1 / (R₂ + h)) := by
    have h1 : R₁ + h ≠ 0 := by linarith
    have h2 : R₂ + h ≠ 0 := by linarith
    field_simp
  linarith

/-- AM-HM for two positive reals: `4 / (a + b) ≤ 1 / a + 1 / b`. -/
theorem am_hm_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  have hab : 0 < a + b := by linarith
  rw [one_div, one_div, inv_add_inv ha.ne' hb.ne', div_le_div_iff₀ hab (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem tripod_ratio_le {a₁ a₂ S₀ S : ℝ} (ha₁ : 0 ≤ a₁) (h12 : a₁ ≤ a₂) (hS₀ : 0 < S₀)
    (hS : S₀ ≤ S) : a₁ ^ 2 * S₀ / (a₁ * S₀ + 1) ≤ a₂ ^ 2 * S / (a₂ * S + 1) := by
  have hd1 : 0 < a₁ * S₀ + 1 := by nlinarith
  have hd2 : 0 < a₂ * S + 1 := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have ha₂ : 0 ≤ a₂ := ha₁.trans h12
  have hS' : 0 ≤ S := hS₀.le.trans hS
  have h1 : a₁ ^ 2 * S₀ ≤ a₂ ^ 2 * S := by
    calc a₁ ^ 2 * S₀ ≤ a₂ ^ 2 * S₀ := mul_le_mul_of_nonneg_right (by nlinarith) hS₀.le
      _ ≤ a₂ ^ 2 * S := mul_le_mul_of_nonneg_left hS (sq_nonneg a₂)
  have h2 : a₁ * a₂ * (a₁ * S₀ * S) ≤ a₁ * a₂ * (a₂ * S₀ * S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hS₀.le) hS')
      (mul_nonneg ha₁ ha₂)
  linarith

/-- **Tripod lower bound** (both degenerate and positive arms): for Gromov arms `α₀, α₁, α₂ ≥ 0` with
`α₀ + α₁ = R₁ + R₂`, `α₀ ≤ R₁ + h`, `α₁ ≤ R₂ + h`, `h γ / 2 ≤ α₂`, and `S₀ = 1/(R₁ + h) + 1/(R₂ + h)`,
`(h² S₀ / 4) · γ² / (1 + h γ S₀ / 2) ≤ D*(α) - (R₁ + R₂)`. -/
theorem dstar_sub_ge_tripod {α : Fin 3 → ℝ} {R₁ R₂ h γ : ℝ} (hα : ∀ i, 0 ≤ α i)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hh : 0 < h) (hγ : 0 ≤ γ)
    (hsum : α 0 + α 1 = R₁ + R₂) (h0le : α 0 ≤ R₁ + h) (h1le : α 1 ≤ R₂ + h)
    (h2ge : h * γ / 2 ≤ α 2) :
    (h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) / 4) *
        (γ ^ 2 / (1 + h * γ * (1 / (R₁ + h) + 1 / (R₂ + h)) / 2)) ≤
      CapsetPaper.Dstar α - (R₁ + R₂) := by
  set S₀ := 1 / (R₁ + h) + 1 / (R₂ + h) with hS₀def
  have hR₁h : 0 < R₁ + h := by linarith
  have hR₂h : 0 < R₂ + h := by linarith
  have hS₀ : 0 < S₀ := by positivity
  have hden : 0 < 1 + h * γ * S₀ / 2 := by positivity
  have hlhs : (h ^ 2 * S₀ / 4) * (γ ^ 2 / (1 + h * γ * S₀ / 2)) =
      (h * γ / 2) ^ 2 * S₀ / ((h * γ / 2) * S₀ + 1) := by
    field_simp
    ring
  rw [hlhs]
  by_cases hzero : α 0 = 0 ∨ α 1 = 0 ∨ α 2 = 0
  · have hD : CapsetPaper.Dstar α - (R₁ + R₂) = α 2 := by
      unfold CapsetPaper.Dstar
      rw [ite_eq_left hzero]
      linarith
    rw [hD]
    have h1 : (h * γ / 2) ^ 2 * S₀ / ((h * γ / 2) * S₀ + 1) ≤ h * γ / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < (h * γ / 2) * S₀ + 1)]
      have : 0 ≤ h * γ / 2 := by positivity
      nlinarith
    exact h1.trans h2ge
  · push Not at hzero
    obtain ⟨hα0, hα1, hα2⟩ := hzero
    have hp0 : 0 < α 0 := lt_of_le_of_ne (hα 0) (Ne.symm hα0)
    have hp1 : 0 < α 1 := lt_of_le_of_ne (hα 1) (Ne.symm hα1)
    have hp2 : 0 < α 2 := lt_of_le_of_ne (hα 2) (Ne.symm hα2)
    set S := (α 0)⁻¹ + (α 1)⁻¹ with hSdef
    have hSge : S₀ ≤ S := by
      rw [hS₀def, hSdef, one_div, one_div]
      exact add_le_add (inv_anti₀ hp0 h0le) (inv_anti₀ hp1 h1le)
    have hD : CapsetPaper.Dstar α - (R₁ + R₂) = (α 2) ^ 2 * S / ((α 2) * S + 1) := by
      unfold CapsetPaper.Dstar
      have hnz : ¬ (α 0 = 0 ∨ α 1 = 0 ∨ α 2 = 0) := by
        rintro (h' | h' | h') <;> [exact hα0 h'; exact hα1 h'; exact hα2 h']
      rw [ite_eq_right hnz]
      have hSpos : 0 < S := by positivity
      have htot : 0 < S + (α 2)⁻¹ := by positivity
      have heq : (α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹ = S + (α 2)⁻¹ := rfl
      rw [heq]
      have h2 : α 2 - (S + (α 2)⁻¹)⁻¹ = (α 2) ^ 2 * S / (α 2 * S + 1) := by
        have haS : α 2 * S + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    rw [hD]
    exact tripod_ratio_le (by positivity) h2ge hS₀ hSge

end CapsetPaper.PartI.QH
