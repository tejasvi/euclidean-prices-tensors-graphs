module

public import CapsetPaper.PartI.Euclid.FlatAdm
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Lemma 5.3: monotonicity and concavity of `𝒲`

`𝒲(R_a, R_b, h, c) = ½[R_a + R_b + (R_a² + h² + 2R_a hc)^{1/2} + (R_b² + h² - 2R_b hc)^{1/2}]`
(`CompHyp.ConeCert.calW`).

* In `R_a` (and `R_b`): `R_a² + h² + 2R_a hc = (R_a + hc)² + h²(1 - c²)`, and for `m ≥ 0` the map
  `t ↦ t + √((t + e)² + m)` is nondecreasing on `ℝ`, while `√((t + e)² + m)` is `1`-Lipschitz; so
  every slope lies in `[0, 1]`.
* In `h`: with `e = (c, √(1 - c²))`, `A = (R_a, 0)`, `B = (R_b, 0)` in `ℝ²`, the two roots are
  `|he + A|` and `|he - B|`; their sum is convex in `h` and at least `|A| + |B|` (its value at
  `0`), hence nondecreasing on `[0, ∞)`; each root is `1`-Lipschitz in `h`.
* In `c`: square roots of affine functions, nonnegative on `[-1, 1]`, are concave.
* Derivatives: a derivative is a limit of slopes, so it lies in `[0, 1]`.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open Set Filter Topology CapsetPaper.Geom CapsetPaper.CompHyp.ConeCert

/-! ### Slopes and derivatives -/

/-- A function monotone on `[x, ∞)` has a nonnegative derivative at `x`. -/
theorem deriv_nonneg_of_monotoneOn_Ici {f : ℝ → ℝ} {D x : ℝ} (hf : MonotoneOn f (Ici x))
    (hD : HasDerivAt f D x) : 0 ≤ D := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hD).mono_left
    (nhdsWithin_mono x (show Ioi x ⊆ {t | t ≠ x} from fun t ht => ne_of_gt ht))
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hf (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht.le))
    (sub_nonneg.2 ht.le)

/-- A function with all slopes `≤ 1` has derivative `≤ 1`. -/
theorem deriv_le_one_of_slope {f : ℝ → ℝ} {D x : ℝ} (hf : ∀ s t, s < t → f t - f s ≤ t - s)
    (hD : HasDerivAt f D x) : D ≤ 1 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hD) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x)
  rw [slope_def_field]
  rcases lt_or_gt_of_ne ht with h | h
  · rw [div_le_one_of_neg (by linarith)]
    linarith [hf t x h]
  · rw [div_le_one (by linarith)]
    exact hf x t h

/-! ### One-variable facts -/

/-- `t ↦ t + √((t + e)² + m)` is nondecreasing for `m ≥ 0`. -/
theorem add_sqrt_mono {m : ℝ} (hm : 0 ≤ m) (e : ℝ) :
    Monotone fun t : ℝ => t + Real.sqrt ((t + e) ^ 2 + m) := by
  intro s t hst
  simp only
  have hS : 0 ≤ Real.sqrt ((t + e) ^ 2 + m) := Real.sqrt_nonneg _
  have hS2 : Real.sqrt ((t + e) ^ 2 + m) ^ 2 = (t + e) ^ 2 + m := Real.sq_sqrt (by positivity)
  have hSv : -(t + e) ≤ Real.sqrt ((t + e) ^ 2 + m) := by
    rw [neg_le]
    calc -Real.sqrt ((t + e) ^ 2 + m) ≤ -|t + e| := by
          rw [neg_le_neg_iff]
          calc |t + e| = Real.sqrt ((t + e) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt ((t + e) ^ 2 + m) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ t + e := neg_abs_le _
  have : Real.sqrt ((s + e) ^ 2 + m) ≤ (t - s) + Real.sqrt ((t + e) ^ 2 + m) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hst) (show 0 ≤ (t + e) + Real.sqrt ((t + e) ^ 2 + m) by
      linarith)]
  linarith

/-- `√(X² + m)` is `1`-Lipschitz in `X`. -/
theorem sqrt_sq_add_sub_le {m : ℝ} (hm : 0 ≤ m) (X Y : ℝ) :
    Real.sqrt (X ^ 2 + m) - Real.sqrt (Y ^ 2 + m) ≤ |X - Y| := by
  have hY : 0 ≤ Real.sqrt (Y ^ 2 + m) := Real.sqrt_nonneg _
  have hY2 : Real.sqrt (Y ^ 2 + m) ^ 2 = Y ^ 2 + m := Real.sq_sqrt (by positivity)
  have hYa : |Y| ≤ Real.sqrt (Y ^ 2 + m) := by
    calc |Y| = Real.sqrt (Y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (Y ^ 2 + m) := Real.sqrt_le_sqrt (by linarith)
  have : Real.sqrt (X ^ 2 + m) ≤ |X - Y| + Real.sqrt (Y ^ 2 + m) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : 2 * Y * (X - Y) ≤ 2 * Real.sqrt (Y ^ 2 + m) * |X - Y| := by
      have := abs_mul Y (X - Y)
      have h2 : Y * (X - Y) ≤ |Y| * |X - Y| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (X - Y)]
    have h3 : (X - Y) ^ 2 = |X - Y| ^ 2 := (sq_abs _).symm
    nlinarith
  linarith

/-! ### The building blocks of `𝒲` -/

theorem sq_form_a (t h c : ℝ) :
    t ^ 2 + h ^ 2 + 2 * t * h * c = (t + h * c) ^ 2 + h ^ 2 * (1 - c ^ 2) := by ring

theorem sq_form_b (t h c : ℝ) :
    t ^ 2 + h ^ 2 - 2 * t * h * c = (t - h * c) ^ 2 + h ^ 2 * (1 - c ^ 2) := by ring

theorem one_sub_sq_nonneg {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) : 0 ≤ 1 - c ^ 2 := by
  nlinarith [hc.1, hc.2]

theorem calW_Ra_form (t Rb h c : ℝ) :
    calW t Rb h c = (t + Real.sqrt ((t + h * c) ^ 2 + h ^ 2 * (1 - c ^ 2))) / 2 +
      (Rb + Real.sqrt (Rb ^ 2 + h ^ 2 - 2 * Rb * h * c)) / 2 := by
  unfold calW
  rw [sq_form_a]
  ring

theorem calW_Rb_form (Ra t h c : ℝ) :
    calW Ra t h c = (t + Real.sqrt ((t + -(h * c)) ^ 2 + h ^ 2 * (1 - c ^ 2))) / 2 +
      (Ra + Real.sqrt (Ra ^ 2 + h ^ 2 + 2 * Ra * h * c)) / 2 := by
  unfold calW
  rw [sq_form_b, ← sub_eq_add_neg]
  ring

theorem calW_h_form (Ra Rb t c : ℝ) :
    calW Ra Rb t c = (Ra + Rb) / 2 + (Real.sqrt ((t + Ra * c) ^ 2 + Ra ^ 2 * (1 - c ^ 2)) +
      Real.sqrt ((t + -(Rb * c)) ^ 2 + Rb ^ 2 * (1 - c ^ 2))) / 2 := by
  unfold calW
  have e1 : Ra ^ 2 + t ^ 2 + 2 * Ra * t * c = (t + Ra * c) ^ 2 + Ra ^ 2 * (1 - c ^ 2) := by ring
  have e2 : Rb ^ 2 + t ^ 2 - 2 * Rb * t * c = (t + -(Rb * c)) ^ 2 + Rb ^ 2 * (1 - c ^ 2) := by
    ring
  rw [e1, e2]
  ring

theorem calW_Ra_mono {Rb h c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    Monotone fun t => calW t Rb h c := by
  intro s t hst
  simp only [calW_Ra_form]
  have := add_sqrt_mono (mul_nonneg (sq_nonneg h) (one_sub_sq_nonneg hc)) (h * c) hst
  simp only at this
  linarith

theorem calW_Ra_slope {Rb h c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (s t : ℝ) (hst : s < t) :
    calW t Rb h c - calW s Rb h c ≤ t - s := by
  simp only [calW_Ra_form]
  have := sqrt_sq_add_sub_le (mul_nonneg (sq_nonneg h) (one_sub_sq_nonneg hc)) (t + h * c)
    (s + h * c)
  rw [show t + h * c - (s + h * c) = t - s by ring, abs_of_pos (sub_pos.2 hst)] at this
  linarith

theorem calW_Rb_mono {Ra h c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    Monotone fun t => calW Ra t h c := by
  intro s t hst
  simp only [calW_Rb_form]
  have := add_sqrt_mono (mul_nonneg (sq_nonneg h) (one_sub_sq_nonneg hc)) (-(h * c)) hst
  simp only at this
  linarith

theorem calW_Rb_slope {Ra h c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (s t : ℝ) (hst : s < t) :
    calW Ra t h c - calW Ra s h c ≤ t - s := by
  simp only [calW_Rb_form]
  have := sqrt_sq_add_sub_le (mul_nonneg (sq_nonneg h) (one_sub_sq_nonneg hc)) (t + -(h * c))
    (s + -(h * c))
  rw [show t + -(h * c) - (s + -(h * c)) = t - s by ring, abs_of_pos (sub_pos.2 hst)] at this
  linarith

theorem calW_h_slope {Ra Rb c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (s t : ℝ) (hst : s < t) :
    calW Ra Rb t c - calW Ra Rb s c ≤ t - s := by
  simp only [calW_h_form]
  have h1 := sqrt_sq_add_sub_le (mul_nonneg (sq_nonneg Ra) (one_sub_sq_nonneg hc)) (t + Ra * c)
    (s + Ra * c)
  have h2 := sqrt_sq_add_sub_le (mul_nonneg (sq_nonneg Rb) (one_sub_sq_nonneg hc))
    (t + -(Rb * c)) (s + -(Rb * c))
  rw [show t + Ra * c - (s + Ra * c) = t - s by ring, abs_of_pos (sub_pos.2 hst)] at h1
  rw [show t + -(Rb * c) - (s + -(Rb * c)) = t - s by ring, abs_of_pos (sub_pos.2 hst)] at h2
  linarith

/-! ### Monotonicity in `h` -/

theorem norm_mkE2 (a b : ℝ) : ‖mkE2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [mkE2]

theorem calW_h_norm_form {Ra Rb c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    calW Ra Rb t c = (Ra + Rb) / 2 +
      (‖t • mkE2 c (Real.sqrt (1 - c ^ 2)) + mkE2 Ra 0‖ +
        ‖t • mkE2 c (Real.sqrt (1 - c ^ 2)) - mkE2 Rb 0‖) / 2 := by
  have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (one_sub_sq_nonneg hc)
  have ea : t • mkE2 c (Real.sqrt (1 - c ^ 2)) + mkE2 Ra 0 =
      mkE2 (t * c + Ra) (t * Real.sqrt (1 - c ^ 2)) := by
    ext i; fin_cases i <;> simp [mkE2]
  have eb : t • mkE2 c (Real.sqrt (1 - c ^ 2)) - mkE2 Rb 0 =
      mkE2 (t * c - Rb) (t * Real.sqrt (1 - c ^ 2)) := by
    ext i; fin_cases i <;> simp [mkE2]
  have r1 : (t * c + Ra) ^ 2 + (t * Real.sqrt (1 - c ^ 2)) ^ 2 = Ra ^ 2 + t ^ 2 + 2 * Ra * t * c := by
    rw [mul_pow, hs]; ring
  have r2 : (t * c - Rb) ^ 2 + (t * Real.sqrt (1 - c ^ 2)) ^ 2 = Rb ^ 2 + t ^ 2 - 2 * Rb * t * c := by
    rw [mul_pow, hs]; ring
  rw [ea, eb, norm_mkE2, norm_mkE2, r1, r2]
  unfold calW
  ring

theorem calW_h_monotoneOn {Ra Rb c : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hc : c ∈ Icc (-1 : ℝ) 1) : MonotoneOn (fun t => calW Ra Rb t c) (Ici 0) := by
  intro s hs t ht hst
  simp only [calW_h_norm_form hc]
  set e := mkE2 c (Real.sqrt (1 - c ^ 2))
  set A := mkE2 Ra 0
  set B := mkE2 Rb 0
  rw [mem_Ici] at hs ht
  -- `|A| + |B| ≤ |te + A| + |te - B|`
  have hAB : ‖A‖ + ‖B‖ ≤ ‖t • e + A‖ + ‖t • e - B‖ := by
    have hA : ‖A‖ = Ra := by
      simp only [A, norm_mkE2]; rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hRa]
    have hB : ‖B‖ = Rb := by
      simp only [B, norm_mkE2]; rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hRb]
    have hsum : ‖A + B‖ = Ra + Rb := by
      have : A + B = mkE2 (Ra + Rb) 0 := by ext i; fin_cases i <;> simp [A, B, mkE2]
      rw [this, norm_mkE2, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq (by linarith)]
    calc ‖A‖ + ‖B‖ = ‖A + B‖ := by rw [hA, hB, hsum]
      _ = ‖(t • e + A) - (t • e - B)‖ := by congr 1; abel
      _ ≤ ‖t • e + A‖ + ‖t • e - B‖ := norm_sub_le _ _
  rcases ht.eq_or_lt with h0 | htpos
  · -- `t = 0`, so `s = 0`
    have : s = t := le_antisymm hst (h0 ▸ hs)
    rw [this]
  · set l := s / t with hl
    have hl0 : 0 ≤ l := div_nonneg hs htpos.le
    have hl1 : l ≤ 1 := (div_le_one htpos).2 hst
    have hst' : s = l * t := by rw [hl, div_mul_cancel₀ _ htpos.ne']
    have ha : ‖s • e + A‖ ≤ l * ‖t • e + A‖ + (1 - l) * ‖A‖ := by
      have : s • e + A = l • (t • e + A) + (1 - l) • A := by
        rw [hst', smul_add, smul_smul, sub_smul, one_smul]; abel
      rw [this]
      calc ‖l • (t • e + A) + (1 - l) • A‖ ≤ ‖l • (t • e + A)‖ + ‖(1 - l) • A‖ := norm_add_le _ _
        _ = l * ‖t • e + A‖ + (1 - l) * ‖A‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hl0, Real.norm_of_nonneg (by linarith)]
    have hb : ‖s • e - B‖ ≤ l * ‖t • e - B‖ + (1 - l) * ‖B‖ := by
      have : s • e - B = l • (t • e - B) + (1 - l) • (-B) := by
        rw [hst', smul_sub, smul_smul, smul_neg, sub_smul, one_smul]; abel
      rw [this]
      calc ‖l • (t • e - B) + (1 - l) • (-B)‖ ≤ ‖l • (t • e - B)‖ + ‖(1 - l) • (-B)‖ :=
            norm_add_le _ _
        _ = l * ‖t • e - B‖ + (1 - l) * ‖B‖ := by
          rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hl0,
            Real.norm_of_nonneg (by linarith)]
    have h1l : 0 ≤ 1 - l := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hAB h1l]

/-! ### Concavity in `c` -/

theorem concaveOn_sqrt_affine {K L : ℝ} (hK : ∀ c ∈ Icc (-1 : ℝ) 1, 0 ≤ K + L * c) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun c => Real.sqrt (K + L * c)) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := Real.strictConcaveOn_sqrt.concaveOn.2 (mem_Ici.2 (hK x hx)) (mem_Ici.2 (hK y hy))
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  calc a * Real.sqrt (K + L * x) + b * Real.sqrt (K + L * y) ≤
      Real.sqrt (a * (K + L * x) + b * (K + L * y)) := h
    _ = Real.sqrt (K + L * (a * x + b * y)) := by
      congr 1
      have : K = (a + b) * K := by rw [hab, one_mul]
      nlinarith [this]

theorem calW_concave {Ra Rb h : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb) (hh : 0 ≤ h) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun c => calW Ra Rb h c) := by
  have h1 : ConcaveOn ℝ (Icc (-1 : ℝ) 1)
      (fun c => Real.sqrt ((Ra ^ 2 + h ^ 2) + (2 * Ra * h) * c)) :=
    concaveOn_sqrt_affine fun c hc => by
      nlinarith [mul_nonneg (mul_nonneg hRa hh) (show 0 ≤ c + 1 by linarith [hc.1]),
        sq_nonneg (Ra - h)]
  have h2 : ConcaveOn ℝ (Icc (-1 : ℝ) 1)
      (fun c => Real.sqrt ((Rb ^ 2 + h ^ 2) + (-(2 * Rb * h)) * c)) :=
    concaveOn_sqrt_affine fun c hc => by
      nlinarith [mul_nonneg (mul_nonneg hRb hh) (show 0 ≤ 1 - c by linarith [hc.2]),
        sq_nonneg (Rb - h)]
  have h3 := ((concaveOn_const (Ra + Rb) (convex_Icc (-1 : ℝ) 1)).add (h1.add h2)).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine h3.congr fun c _ => ?_
  simp only [Pi.add_apply, smul_eq_mul, calW]
  rw [show Ra ^ 2 + h ^ 2 + 2 * Ra * h * c = (Ra ^ 2 + h ^ 2) + (2 * Ra * h) * c by ring,
    show Rb ^ 2 + h ^ 2 - 2 * Rb * h * c = (Rb ^ 2 + h ^ 2) + (-(2 * Rb * h)) * c by ring]
  ring

/-! ### Lemma 5.3 -/

/-- **Lemma 5.3.** -/
theorem lemma_5_3 : Lemma5_3 := by
  refine ⟨fun Rb h c _ _ hc => (calW_Ra_mono hc).monotoneOn _,
    fun Ra h c _ _ hc => (calW_Rb_mono hc).monotoneOn _,
    fun Ra Rb c hRa hRb hc => calW_h_monotoneOn hRa hRb hc,
    fun Ra Rb h hRa hRb hh => calW_concave hRa hRb hh,
    fun Ra Rb h c D hRa hRb hh hc => ⟨fun hD => ?_, fun hD => ?_, fun hD => ?_⟩⟩
  · exact ⟨deriv_nonneg_of_monotoneOn_Ici ((calW_Ra_mono hc).monotoneOn _) hD,
      deriv_le_one_of_slope (calW_Ra_slope hc) hD⟩
  · exact ⟨deriv_nonneg_of_monotoneOn_Ici ((calW_Rb_mono hc).monotoneOn _) hD,
      deriv_le_one_of_slope (calW_Rb_slope hc) hD⟩
  · exact ⟨deriv_nonneg_of_monotoneOn_Ici ((calW_h_monotoneOn hRa hRb hc).mono
        (Ici_subset_Ici.2 hh)) hD,
      deriv_le_one_of_slope (calW_h_slope hc) hD⟩

end CapsetPaper.PartI.Euclid

end
