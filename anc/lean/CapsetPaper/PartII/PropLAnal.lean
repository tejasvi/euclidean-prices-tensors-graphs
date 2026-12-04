module

public import CapsetPaper.PartII.Defs

/-!
# Proposition L: the analytic part

* `omega_le`: `ω(x, y, z) ≤ B` when the three pair sums `c₀ = x+y`, `c₁ = x+z`, `c₂ = y+z` are at most
  `B` and, in the first case of `ω`, `√B ≤ ∑_k √(B - c_k)`.  In the second case `ω` is the largest
  pair sum; in the first case `r = ω` satisfies `∑_k √(r - c_k) = √r` (the identity of the proof of
  Lemma 8.5), and `t ↦ ∑_k √(t - c_k) - √t` increases (`sqrt_diff_mono`, no derivatives).
* `star_ineq`: the inequality `(*)` of the proof of Proposition L, `√L_m ≤ ∑_k √(L_m - c̄_k)` with
  `c̄_k = a_k(n - a_k) - 2`, for every composition `a₀ + a₁ + a₂ = n = 2m+1` with parts `≥ 1`.
  With `s = a - n/2`, `δ = 1/(2(m+1))`: `L_m - c̄ = s² - δ`; the chord bound for the concave
  `t ↦ √(t² - δ)` on `[½, m - ½]` (`chord_bound`) when all parts are `≤ m`, the bound
  `√(t² - δ) ≥ t - (½ - √(¼ - δ))` (`sqrt_ge_sub`) otherwise, and `√L_m = 2√(¼ - δ) + √((m-½)² - δ)`.
-/

@[expose] public section

namespace CapsetPaper.PartII.PropL

open Real

/-! ### The two cases of `ω` -/

/-- The first case of `ω` (Definition 8.1), with `a = max`, `c = min`, `b` the middle value. -/
abbrev OmegaGeneric (x y z : ℝ) : Prop :=
  (max x (max y z) + (x + y + z - max x (max y z) - min x (min y z))) * min x (min y z) >
    max x (max y z) * (x + y + z - max x (max y z) - min x (min y z))

theorem omega_eq (x y z : ℝ) :
    ω x y z = if OmegaGeneric x y z then (x * y + y * z + z * x) ^ 2 / (4 * x * y * z)
      else x + y + z - min x (min y z) := by
  unfold ω OmegaGeneric
  simp only
  split_ifs <;> ring

theorem generic_sorted {A B C : ℝ} (hC : 0 ≤ C) (hCB : C ≤ B) (hBA : B ≤ A)
    (h : (A + B) * C > A * B) :
    0 < C ∧ 0 < A * B + A * C - B * C ∧ 0 < A * B + B * C - A * C ∧
      0 < A * C + B * C - A * B := by
  have hC' : 0 < C := by
    by_contra hc
    push Not at hc
    have : C = 0 := le_antisymm hc hC
    subst this
    nlinarith [mul_nonneg (hCB.trans hBA) hCB]
  have hB : 0 < B := lt_of_lt_of_le hC' hCB
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  refine ⟨hC', ?_, ?_, by linarith⟩
  · nlinarith [mul_pos hA hB, mul_nonneg hC (sub_nonneg.2 hBA)]
  · nlinarith [mul_pos hA hB, mul_nonneg (sub_nonneg.2 hCB) hA.le, mul_pos hC' hC']

/-- Positivity in the first case: `x, y, z > 0` and the strict triangle inequality for
`1/x, 1/y, 1/z`. -/
theorem generic_facts {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : OmegaGeneric x y z) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < y * z + z * x - x * y ∧ 0 < x * y + y * z - z * x ∧
      0 < x * y + z * x - y * z := by
  unfold OmegaGeneric at h
  rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz <;>
    rcases le_total x z with hxz | hxz <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hxy, hyz, hxz] at h <;>
    · obtain ⟨hC, h1, h2, h3⟩ := generic_sorted (by linarith) (by linarith) (by linarith) h
      first
        | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        | (have hyx : y = x := by linarith
           have hzx : z = x := by linarith
           subst hyx hzx
           exact ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith⟩)

/-- The tripod identity in the first case: with `r = (xy+yz+zx)²/(4xyz)`, each pair sum is at most
`r` and `∑_k √(r - c_k) = √r`. -/
theorem generic_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : 0 < y * z + z * x - x * y) (h2 : 0 < x * y + y * z - z * x)
    (h3 : 0 < x * y + z * x - y * z) :
    x + y ≤ (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) ∧
      x + z ≤ (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) ∧
      y + z ≤ (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) ∧
      √((x * y + y * z + z * x) ^ 2 / (4 * x * y * z) - (x + y)) +
        √((x * y + y * z + z * x) ^ 2 / (4 * x * y * z) - (x + z)) +
        √((x * y + y * z + z * x) ^ 2 / (4 * x * y * z) - (y + z)) =
      √((x * y + y * z + z * x) ^ 2 / (4 * x * y * z)) := by
  set P := x * y * z with hP
  have hP0 : 0 < P := by positivity
  set q := √P with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hP0
  have hqq : q ^ 2 = P := Real.sq_sqrt hP0.le
  set r := (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) with hr
  have key : ∀ A : ℝ, 0 < A → ∀ c : ℝ, r - c = (A / (2 * q)) ^ 2 → √(r - c) = A / (2 * q) :=
    fun A hA c h => by rw [h]; exact Real.sqrt_sq (by positivity)
  have e1 : r - (x + y) = ((y * z + z * x - x * y) / (2 * q)) ^ 2 := by
    rw [div_pow, mul_pow, hqq, hr, hP]; field_simp; ring
  have e2 : r - (x + z) = ((x * y + y * z - z * x) / (2 * q)) ^ 2 := by
    rw [div_pow, mul_pow, hqq, hr, hP]; field_simp; ring
  have e3 : r - (y + z) = ((x * y + z * x - y * z) / (2 * q)) ^ 2 := by
    rw [div_pow, mul_pow, hqq, hr, hP]; field_simp; ring
  have e0 : r = ((x * y + y * z + z * x) / (2 * q)) ^ 2 := by
    rw [div_pow, mul_pow, hqq, hr, hP]; ring
  refine ⟨by nlinarith [sq_nonneg ((y * z + z * x - x * y) / (2 * q))],
    by nlinarith [sq_nonneg ((x * y + y * z - z * x) / (2 * q))],
    by nlinarith [sq_nonneg ((x * y + z * x - y * z) / (2 * q))], ?_⟩
  rw [key _ h1 _ e1, key _ h2 _ e2, key _ h3 _ e3, e0,
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-! ### Monotonicity -/

/-- `√r - √B ≤ √(r - c) - √(B - c)` for `0 ≤ c ≤ B < r`. -/
theorem sqrt_diff_mono {r B c : ℝ} (hc : 0 ≤ c) (hcB : c ≤ B) (hBr : B < r) :
    √r - √B ≤ √(r - c) - √(B - c) := by
  set p := √(r - c)
  set q := √(B - c)
  set P := √r
  set Q := √B
  have hp2 : p ^ 2 = r - c := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = B - c := Real.sq_sqrt (by linarith)
  have hP2 : P ^ 2 = r := Real.sq_sqrt (by linarith)
  have hQ2 : Q ^ 2 = B := Real.sq_sqrt (by linarith)
  have hpP : p ≤ P := Real.sqrt_le_sqrt (by linarith)
  have hqQ : q ≤ Q := Real.sqrt_le_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.2 (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hqp : q < p := by nlinarith
  have hQP : Q < P := by nlinarith
  -- `(p - q)(p + q) = r - B = (P - Q)(P + Q)` and `p + q ≤ P + Q`
  have hid : (p - q) * (p + q) = (P - Q) * (P + Q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hpP hqQ) (sub_nonneg.2 hqp.le)]

/-- If `∑_k √(r - c_k) = √r` and `√B ≤ ∑_k √(B - c_k)` with `0 ≤ c_k ≤ B, r`, then `r ≤ B`. -/
theorem le_of_sqrt_sums {r B c₀ c₁ c₂ : ℝ} (h0 : 0 ≤ c₀) (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (hB0 : c₀ ≤ B) (hB1 : c₁ ≤ B) (hB2 : c₂ ≤ B)
    (hr : √(r - c₀) + √(r - c₁) + √(r - c₂) = √r)
    (hB : √B ≤ √(B - c₀) + √(B - c₁) + √(B - c₂)) : r ≤ B := by
  by_contra hlt
  push Not at hlt
  have m0 := sqrt_diff_mono h0 hB0 hlt
  have m1 := sqrt_diff_mono h1 hB1 hlt
  have m2 := sqrt_diff_mono h2 hB2 hlt
  have hmono : √B < √r := Real.sqrt_lt_sqrt (by linarith) hlt
  linarith

/-- **`ω ≤ B`** from bounds on the pair sums. -/
theorem omega_le {x y z B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : x + y ≤ B) (hxz : x + z ≤ B) (hyz : y + z ≤ B)
    (hgen : OmegaGeneric x y z → √B ≤ √(B - (x + y)) + √(B - (x + z)) + √(B - (y + z))) :
    ω x y z ≤ B := by
  rw [omega_eq]
  split_ifs with hg
  · obtain ⟨hx', hy', hz', h1, h2, h3⟩ := generic_facts hx hy hz hg
    obtain ⟨hr0, hr1, hr2, hid⟩ := generic_identity hx' hy' hz' h1 h2 h3
    exact le_of_sqrt_sums (by linarith) (by linarith) (by linarith) hxy hxz hyz hid (hgen hg)
  · rcases min_cases x (min y z) with ⟨hm, -⟩ | ⟨hm, -⟩
    · rw [hm]; linarith
    · rcases min_cases y z with ⟨hm', -⟩ | ⟨hm', -⟩ <;> rw [hm, hm'] <;> linarith

/-! ### The inequality `(*)` -/

/-- The **chord bound** for the concave function `t ↦ √(t² - δ)` on `[½, M]`. -/
theorem chord_bound {δ M t : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hM : 1 / 2 < M)
    (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ M) :
    ((M - t) * √(1 / 4 - δ) + (t - 1 / 2) * √(M ^ 2 - δ)) / (M - 1 / 2) ≤ √(t ^ 2 - δ) := by
  set h₁ := √(1 / 4 - δ) with hh₁
  set h₂ := √(M ^ 2 - δ) with hh₂
  have e1 : h₁ ^ 2 = 1 / 4 - δ := Real.sq_sqrt (by linarith)
  have e2 : h₂ ^ 2 = M ^ 2 - δ := Real.sq_sqrt (by nlinarith)
  have hh₁0 : 0 ≤ h₁ := Real.sqrt_nonneg _
  have hh₂0 : 0 ≤ h₂ := Real.sqrt_nonneg _
  have hprod : h₁ * h₂ ≤ M / 2 - δ := by
    have hsq : (h₁ * h₂) ^ 2 ≤ (M / 2 - δ) ^ 2 := by
      rw [mul_pow, e1, e2]
      nlinarith [mul_nonneg hδ.le (sq_nonneg (M - 1 / 2))]
    exact (pow_le_pow_iff_left₀ (mul_nonneg hh₁0 hh₂0) (by linarith)
      (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  have hD : 0 < M - 1 / 2 := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hexp : ((M - t) * h₁ + (t - 1 / 2) * h₂) ^ 2 =
      (M - t) ^ 2 * h₁ ^ 2 + (t - 1 / 2) ^ 2 * h₂ ^ 2 + 2 * (M - t) * (t - 1 / 2) * (h₁ * h₂) := by
    ring
  rw [hexp, e1, e2]
  have hpq : 0 ≤ 2 * (M - t) * (t - 1 / 2) := by
    have := mul_nonneg (sub_nonneg.2 ht2) (sub_nonneg.2 ht1)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hprod hpq]

/-- `√(t² - δ) ≥ t - (½ - √(¼ - δ))` for `t ≥ ½` (`t - √(t² - δ) = δ/(t + √(t² - δ))` decreases). -/
theorem sqrt_ge_sub {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (ht : 1 / 2 ≤ t) :
    t - (1 / 2 - √(1 / 4 - δ)) ≤ √(t ^ 2 - δ) := by
  set h₁ := √(1 / 4 - δ)
  set g := √(t ^ 2 - δ)
  have e1 : h₁ ^ 2 = 1 / 4 - δ := Real.sq_sqrt (by linarith)
  have eg : g ^ 2 = t ^ 2 - δ := Real.sq_sqrt (by nlinarith)
  have hh₁0 : 0 ≤ h₁ := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hh₁g : h₁ ≤ g := Real.sqrt_le_sqrt (by nlinarith)
  have hh₁half : h₁ ≤ 1 / 2 := by nlinarith
  have hgt : g ≤ t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add ht hh₁g) (sub_nonneg.2 hh₁half)]

/-- `√L_m = 2√(¼ - δ) + √((m - ½)² - δ)` with `δ = 1/(2(m+1))`. -/
theorem sqrt_Lm_eq (m : ℕ) (hm : 2 ≤ m) :
    √(Lm m) = 2 * √(1 / 4 - 1 / (2 * ((m : ℝ) + 1))) +
      √(((m : ℝ) - 1 / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1))) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set q := √(((m : ℝ) - 1) / ((m : ℝ) + 1)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = ((m : ℝ) - 1) / ((m : ℝ) + 1) := Real.sq_sqrt (by
    apply div_nonneg <;> linarith)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have a1 : 1 / 4 - 1 / (2 * ((m : ℝ) + 1)) = (q / 2) ^ 2 := by
    rw [div_pow, hqq]; field_simp; ring
  have a2 : ((m : ℝ) - 1 / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1)) = ((2 * m + 1) * q / 2) ^ 2 := by
    rw [div_pow, mul_pow, hqq]; field_simp; ring
  have a3 : Lm m = ((2 * m + 3) * q / 2) ^ 2 := by
    rw [div_pow, mul_pow, hqq]; unfold Lm; field_simp; ring
  rw [a1, a2, a3, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

/-- `L_m - (a(n-a) - 2) = (a - n/2)² - δ`, `n = 2m+1`, `δ = 1/(2(m+1))`. -/
theorem Lm_sub_cbar (m : ℕ) (a : ℝ) :
    Lm m - (a * (2 * m + 1 - a) - 2) = (a - (2 * m + 1) / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1)) := by
  unfold Lm
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The inequality `(*)` when one part is `≥ m + 1` (here the first). -/
theorem star_big (m : ℕ) (hm : 2 ≤ m) {a₀ a₁ a₂ : ℝ} (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂)
    (h0 : (m : ℝ) + 1 ≤ a₀) (hsum : a₀ + a₁ + a₂ = 2 * m + 1) :
    √(Lm m) < √((a₀ - (2 * m + 1) / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1))) +
      √((a₁ - (2 * m + 1) / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1))) +
      √((a₂ - (2 * m + 1) / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1))) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set δ := 1 / (2 * ((m : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 4 := by rw [hδ, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have t0 : (1 : ℝ) / 2 ≤ a₀ - (2 * m + 1) / 2 := by linarith
  have t1 : (1 : ℝ) / 2 ≤ (2 * m + 1) / 2 - a₁ := by linarith
  have t2 : (1 : ℝ) / 2 ≤ (2 * m + 1) / 2 - a₂ := by linarith
  have s0 := sqrt_ge_sub hδ0 hδ1 t0
  have s1 := sqrt_ge_sub hδ0 hδ1 t1
  have s2 := sqrt_ge_sub hδ0 hδ1 t2
  rw [show ((2 : ℝ) * m + 1) / 2 - a₁ = -(a₁ - (2 * m + 1) / 2) by ring, neg_sq] at s1
  rw [show ((2 : ℝ) * m + 1) / 2 - a₂ = -(a₂ - (2 * m + 1) / 2) by ring, neg_sq] at s2
  rw [sqrt_Lm_eq m hm]
  set h₁ := √(1 / 4 - δ)
  have hh₂ : √(((m : ℝ) - 1 / 2) ^ 2 - δ) ≤ (m : ℝ) - 1 / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; linarith
  have hh₁0 : 0 ≤ h₁ := Real.sqrt_nonneg _
  linarith

/-- The inequality `(*)` when all parts are `≤ m`. -/
theorem star_small (m : ℕ) (hm : 2 ≤ m) {a₀ a₁ a₂ : ℝ} (h0 : 1 ≤ a₀) (h1 : 1 ≤ a₁)
    (h2 : 1 ≤ a₂) (h0' : a₀ ≤ m) (h1' : a₁ ≤ m) (h2' : a₂ ≤ m)
    (hsum : a₀ + a₁ + a₂ = 2 * m + 1) :
    √(Lm m) ≤ √((a₀ - (2 * m + 1) / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1))) +
      √((a₁ - (2 * m + 1) / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1))) +
      √((a₂ - (2 * m + 1) / 2) ^ 2 - 1 / (2 * ((m : ℝ) + 1))) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set δ := 1 / (2 * ((m : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 4 := by rw [hδ, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set M := (m : ℝ) - 1 / 2 with hM
  have hM1 : 1 / 2 < M := by linarith
  have c : ∀ a : ℝ, 1 ≤ a → a ≤ m →
      ((M - ((2 * m + 1) / 2 - a)) * √(1 / 4 - δ) + ((2 * m + 1) / 2 - a - 1 / 2) * √(M ^ 2 - δ)) /
        (M - 1 / 2) ≤ √((a - (2 * m + 1) / 2) ^ 2 - δ) := by
    intro a ha ha'
    have := chord_bound hδ0 hδ1 hM1 (t := (2 * m + 1) / 2 - a) (by linarith) (by linarith)
    rwa [show ((2 * m + 1) / 2 - a) ^ 2 = (a - (2 * m + 1) / 2) ^ 2 by ring] at this
  have c0 := c a₀ h0 h0'
  have c1 := c a₁ h1 h1'
  have c2 := c a₂ h2 h2'
  rw [sqrt_Lm_eq m hm]
  have hD : 0 < M - 1 / 2 := by linarith
  set A := √(1 / 4 - δ) with hA
  set B := √(M ^ 2 - δ) with hB
  have hsum' : ((M - ((2 * m + 1) / 2 - a₀)) * A + ((2 * m + 1) / 2 - a₀ - 1 / 2) * B) / (M - 1 / 2) +
      ((M - ((2 * m + 1) / 2 - a₁)) * A + ((2 * m + 1) / 2 - a₁ - 1 / 2) * B) / (M - 1 / 2) +
      ((M - ((2 * m + 1) / 2 - a₂)) * A + ((2 * m + 1) / 2 - a₂ - 1 / 2) * B) / (M - 1 / 2) =
      2 * A + B := by
    rw [← add_div, ← add_div, div_eq_iff hD.ne']
    linear_combination (A - B) * hM + (A - B) * hsum
  linarith

/-- **The inequality `(*)`** of the proof of Proposition L. -/
theorem star_ineq (m : ℕ) (hm : 2 ≤ m) (a₀ a₁ a₂ : ℕ) (h0 : 1 ≤ a₀) (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂)
    (hsum : a₀ + a₁ + a₂ = 2 * m + 1) :
    √(Lm m) ≤ √(Lm m - ((a₀ : ℝ) * (2 * m + 1 - a₀) - 2)) +
      √(Lm m - ((a₁ : ℝ) * (2 * m + 1 - a₁) - 2)) +
      √(Lm m - ((a₂ : ℝ) * (2 * m + 1 - a₂) - 2)) := by
  rw [Lm_sub_cbar, Lm_sub_cbar, Lm_sub_cbar]
  have hs : (a₀ : ℝ) + a₁ + a₂ = 2 * m + 1 := by exact_mod_cast hsum
  have r0 : (1 : ℝ) ≤ a₀ := by exact_mod_cast h0
  have r1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast h1
  have r2 : (1 : ℝ) ≤ a₂ := by exact_mod_cast h2
  by_cases b0 : m + 1 ≤ a₀
  · exact (star_big m hm r1 r2 (by exact_mod_cast b0) hs).le
  by_cases b1 : m + 1 ≤ a₁
  · have := star_big m hm r0 r2 (a₀ := (a₁ : ℝ)) (by exact_mod_cast b1) (by linarith)
    linarith
  by_cases b2 : m + 1 ≤ a₂
  · have := star_big m hm r0 r1 (a₀ := (a₂ : ℝ)) (by exact_mod_cast b2) (by linarith)
    linarith
  push Not at b0 b1 b2
  exact star_small m hm r0 r1 r2 (by exact_mod_cast Nat.lt_succ_iff.1 b0)
    (by exact_mod_cast Nat.lt_succ_iff.1 b1) (by exact_mod_cast Nat.lt_succ_iff.1 b2) hs

end CapsetPaper.PartII.PropL

end

#print axioms CapsetPaper.PartII.PropL.omega_le
#print axioms CapsetPaper.PartII.PropL.star_ineq
