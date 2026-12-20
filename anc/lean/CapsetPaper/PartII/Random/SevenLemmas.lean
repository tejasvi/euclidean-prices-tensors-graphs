module

public import CapsetPaper.PartII.Random.Defs
public import CapsetPaper.PartII.Colour.OmegaMono

/-!
# Section 8.7 lemmas: Lemma 8.36 (Three points), monotonicity of `ω`, and Lemma 8.33 (Twin reduction)

* `lemma_8_36` (`Lemma_8_36`): for all `α, β, γ ≥ 0` and every pseudometric `d` on `Fin 3`,
  `α d(0, 1) + β d(0, 2) + γ d(1, 2) ≤ ω(α, β, γ) C(d)` (via Gromov arms, optimal 3-point
  probability vector, and Cauchy–Schwarz).
* `omega_mono`: `ω` is non-decreasing in each argument on `[0, ∞)³` (derived directly from
  `lemma_8_36` and the maximizing cut/tripod pseudometrics on `Fin 3`).
* `lemma_8_33` (`Lemma_8_33`): false-twin quotient preserves `weightedEdgeSum ≤ weightedL · Cq`
  for all three metric classes (`IsPseudometric`, `IsPtolemaic`, `IsCAT0Config`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Random

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour

/-! ## Lemma 8.36: Three points -/

theorem omega_ge_pair_sums {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    α + β ≤ ω α β γ ∧ α + γ ≤ ω α β γ ∧ β + γ ≤ ω α β γ := by
  unfold ω; dsimp only
  set a := max α (max β γ)
  set c := min α (min β γ)
  set b := α + β + γ - a - c
  have hab : a + b = α + β + γ - c := by dsimp only [b]; ring
  have hc_le : c ≤ α ∧ c ≤ β ∧ c ≤ γ :=
    ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hcase_c : c = α ∨ c = β ∨ c = γ := by
    dsimp only [c]
    rcases min_cases α (min β γ) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · rcases min_cases β γ with ⟨h', _⟩ | ⟨h', _⟩
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  split_ifs with hcond
  · have hsymm2 : a * b + b * c + c * a = α * β + β * γ + γ * α := by
      have ha_case : a = α ∨ a = β ∨ a = γ := by
        dsimp only [a]
        rcases max_cases α (max β γ) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rcases max_cases β γ with ⟨h', _⟩ | ⟨h', _⟩
          · exact Or.inr (Or.inl (h.trans h'))
          · exact Or.inr (Or.inr (h.trans h'))
      have hge : α ≤ a ∧ β ≤ a ∧ γ ≤ a :=
        ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
          le_trans (le_max_right _ _) (le_max_right _ _)⟩
      rcases ha_case with ha | ha | ha <;> rcases hcase_c with hc | hc | hc
      · have h1 : α = β := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
        have h2 : α = γ := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
        dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · have h1 : β = α := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
        have h2 : β = γ := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
        dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · have h1 : γ = α := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
        have h2 : γ = β := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
        dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
    have hkey : α * β + β * γ + γ * α < 2 * c * (α + β + γ - c) := by
      have : a * b = α * β + β * γ + γ * α - c * (a + b) := by linarith
      rw [hab] at this hcond; linarith
    have hc_pos : 0 < c := by
      by_contra hle; push Not at hle
      have hc0 : c = 0 := le_antisymm hle (by rcases hcase_c with h | h | h <;> linarith)
      rw [hc0] at hkey; nlinarith
    have hαp : 0 < α := lt_of_lt_of_le hc_pos hc_le.1
    have hβp : 0 < β := lt_of_lt_of_le hc_pos hc_le.2.1
    have hγp : 0 < γ := lt_of_lt_of_le hc_pos hc_le.2.2
    have hden : 0 < 4 * α * β * γ := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> rw [le_div_iff₀ hden]
    · nlinarith [sq_nonneg (α * β - γ * (α + β))]
    · nlinarith [sq_nonneg (α * γ - β * (α + γ))]
    · nlinarith [sq_nonneg (β * γ - α * (β + γ))]
  · rw [hab]
    refine ⟨by linarith [hc_le.2.2], by linarith [hc_le.2.1], by linarith [hc_le.1]⟩

theorem cauchy_schwarz_three {A B C ra rb rc : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hra : 0 < ra) (hrb : 0 < rb) (hrc : 0 < rc) :
    (Real.sqrt A + Real.sqrt B + Real.sqrt C) ^ 2 ≤
      (A * ra + B * rb + C * rc) * (1 / ra + 1 / rb + 1 / rc) := by
  have h1 : 2 * Real.sqrt A * Real.sqrt B ≤ A * ra / rb + B * rb / ra := by
    have hsq : 0 ≤ (Real.sqrt A * Real.sqrt (ra / rb) - Real.sqrt B * Real.sqrt (rb / ra)) ^ 2 :=
      sq_nonneg _
    have hs1 : (Real.sqrt A * Real.sqrt (ra / rb)) ^ 2 = A * ra / rb := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (by positivity)]; ring
    have hs2 : (Real.sqrt B * Real.sqrt (rb / ra)) ^ 2 = B * rb / ra := by
      rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (by positivity)]; ring
    have hs3 : Real.sqrt (ra / rb) * Real.sqrt (rb / ra) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show ra / rb * (rb / ra) = 1 by field_simp, Real.sqrt_one]
    nlinarith
  have h2 : 2 * Real.sqrt A * Real.sqrt C ≤ A * ra / rc + C * rc / ra := by
    have hsq : 0 ≤ (Real.sqrt A * Real.sqrt (ra / rc) - Real.sqrt C * Real.sqrt (rc / ra)) ^ 2 :=
      sq_nonneg _
    have hs1 : (Real.sqrt A * Real.sqrt (ra / rc)) ^ 2 = A * ra / rc := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (by positivity)]; ring
    have hs2 : (Real.sqrt C * Real.sqrt (rc / ra)) ^ 2 = C * rc / ra := by
      rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (by positivity)]; ring
    have hs3 : Real.sqrt (ra / rc) * Real.sqrt (rc / ra) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show ra / rc * (rc / ra) = 1 by field_simp, Real.sqrt_one]
    nlinarith
  have h3 : 2 * Real.sqrt B * Real.sqrt C ≤ B * rb / rc + C * rc / rb := by
    have hsq : 0 ≤ (Real.sqrt B * Real.sqrt (rb / rc) - Real.sqrt C * Real.sqrt (rc / rb)) ^ 2 :=
      sq_nonneg _
    have hs1 : (Real.sqrt B * Real.sqrt (rb / rc)) ^ 2 = B * rb / rc := by
      rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (by positivity)]; ring
    have hs2 : (Real.sqrt C * Real.sqrt (rc / rb)) ^ 2 = C * rc / rb := by
      rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (by positivity)]; ring
    have hs3 : Real.sqrt (rb / rc) * Real.sqrt (rc / rb) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show rb / rc * (rc / rb) = 1 by field_simp, Real.sqrt_one]
    nlinarith
  have hL : (Real.sqrt A + Real.sqrt B + Real.sqrt C) ^ 2 =
      A + B + C + 2 * Real.sqrt A * Real.sqrt B + 2 * Real.sqrt A * Real.sqrt C +
        2 * Real.sqrt B * Real.sqrt C := by
    have hsqA := Real.sq_sqrt hA
    have hsqB := Real.sq_sqrt hB
    have hsqC := Real.sq_sqrt hC
    nlinarith
  have hR : (A * ra + B * rb + C * rc) * (1 / ra + 1 / rb + 1 / rc) =
      A + B + C + (A * ra / rb + B * rb / ra) + (A * ra / rc + C * rc / ra) +
        (B * rb / rc + C * rc / rb) := by
    field_simp [hra.ne', hrb.ne', hrc.ne']; ring
  linarith

theorem sqrt_omega_le_sum {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Real.sqrt (ω α β γ) ≤
      Real.sqrt (ω α β γ - (α + β)) + Real.sqrt (ω α β γ - (α + γ)) +
        Real.sqrt (ω α β γ - (β + γ)) := by
  unfold ω; dsimp only
  set a := max α (max β γ)
  set c := min α (min β γ)
  set b := α + β + γ - a - c
  have hab : a + b = α + β + γ - c := by dsimp only [b]; ring
  have hc_le : c ≤ α ∧ c ≤ β ∧ c ≤ γ :=
    ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hcase_c : c = α ∨ c = β ∨ c = γ := by
    dsimp only [c]
    rcases min_cases α (min β γ) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · rcases min_cases β γ with ⟨h', _⟩ | ⟨h', _⟩
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  have hsymm2 : a * b + b * c + c * a = α * β + β * γ + γ * α := by
    have ha_case : a = α ∨ a = β ∨ a = γ := by
      dsimp only [a]
      rcases max_cases α (max β γ) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · rcases max_cases β γ with ⟨h', _⟩ | ⟨h', _⟩
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    have hge : α ≤ a ∧ β ≤ a ∧ γ ≤ a :=
      ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _)⟩
    rcases ha_case with ha | ha | ha <;> rcases hcase_c with hc | hc | hc
    · have h1 : α = β := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
      have h2 : α = γ := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
      dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
    · dsimp only [b]; rw [ha, hc]; ring
    · dsimp only [b]; rw [ha, hc]; ring
    · dsimp only [b]; rw [ha, hc]; ring
    · have h1 : β = α := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
      have h2 : β = γ := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
      dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
    · dsimp only [b]; rw [ha, hc]; ring
    · dsimp only [b]; rw [ha, hc]; ring
    · dsimp only [b]; rw [ha, hc]; ring
    · have h1 : γ = α := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
      have h2 : γ = β := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
      dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
  split_ifs with hcond
  · have hkey : α * β + β * γ + γ * α < 2 * c * (α + β + γ - c) := by
      have : a * b = α * β + β * γ + γ * α - c * (a + b) := by linarith
      rw [hab] at this hcond; linarith
    have hc_pos : 0 < c := by
      by_contra hle; push Not at hle
      have hc0 : c = 0 := le_antisymm hle (by rcases hcase_c with h | h | h <;> linarith)
      rw [hc0] at hkey; nlinarith
    have hαp : 0 < α := lt_of_lt_of_le hc_pos hc_le.1
    have hβp : 0 < β := lt_of_lt_of_le hc_pos hc_le.2.1
    have hγp : 0 < γ := lt_of_lt_of_le hc_pos hc_le.2.2
    set d0 := α * γ + β * γ - α * β
    set d1 := α * β + β * γ - α * γ
    set d2 := α * β + α * γ - β * γ
    have hd0 : 0 < d0 := by
      rcases hcase_c with hc | hc | hc
      · nlinarith [hc_le.2.1, hc_le.2.2]
      · nlinarith [hc_le.1, hc_le.2.2]
      · rw [hc] at hkey; linarith
    have hd1 : 0 < d1 := by
      rcases hcase_c with hc | hc | hc
      · nlinarith [hc_le.2.1, hc_le.2.2]
      · rw [hc] at hkey; linarith
      · nlinarith [hc_le.1, hc_le.2.1]
    have hd2 : 0 < d2 := by
      rcases hcase_c with hc | hc | hc
      · rw [hc] at hkey; linarith
      · nlinarith [hc_le.1, hc_le.2.2]
      · nlinarith [hc_le.1, hc_le.2.1]
    set s := α * β + β * γ + γ * α
    have hs : 0 < s := by positivity
    have hden : 0 < 4 * α * β * γ := by positivity
    have e0 : s ^ 2 / (4 * α * β * γ) - (α + β) = d0 ^ 2 / (4 * α * β * γ) := by
      field_simp [hden.ne']; dsimp only [s, d0]; ring
    have e1 : s ^ 2 / (4 * α * β * γ) - (α + γ) = d1 ^ 2 / (4 * α * β * γ) := by
      field_simp [hden.ne']; dsimp only [s, d1]; ring
    have e2 : s ^ 2 / (4 * α * β * γ) - (β + γ) = d2 ^ 2 / (4 * α * β * γ) := by
      field_simp [hden.ne']; dsimp only [s, d2]; ring
    rw [e0, e1, e2, Real.sqrt_div (sq_nonneg s), Real.sqrt_div (sq_nonneg d0),
      Real.sqrt_div (sq_nonneg d1), Real.sqrt_div (sq_nonneg d2),
      Real.sqrt_sq hs.le, Real.sqrt_sq hd0.le, Real.sqrt_sq hd1.le, Real.sqrt_sq hd2.le]
    have hsum : d0 + d1 + d2 = s := by dsimp only [s, d0, d1, d2]; ring
    rw [← add_div, ← add_div, hsum]
  · push Not at hcond
    have hkey : 2 * c * (α + β + γ - c) ≤ α * β + β * γ + γ * α := by
      have : a * b = α * β + β * γ + γ * α - c * (a + b) := by linarith
      rw [hab] at this hcond; linarith
    have helper : ∀ u v t : ℝ, 0 ≤ t → t ≤ u → t ≤ v → (u + v) * t ≤ u * v →
        Real.sqrt (u + v) ≤ Real.sqrt (u - t) + Real.sqrt (v - t) := by
      intro u v t ht htu htv huv
      have hsq : u + v ≤ (Real.sqrt (u - t) + Real.sqrt (v - t)) ^ 2 := by
        have hu : 0 ≤ u - t := sub_nonneg.mpr htu
        have hv : 0 ≤ v - t := sub_nonneg.mpr htv
        have hprod : t ^ 2 ≤ (u - t) * (v - t) := by nlinarith
        have hsqrt : t ≤ Real.sqrt ((u - t) * (v - t)) :=
          calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht).symm
            _ ≤ Real.sqrt ((u - t) * (v - t)) := Real.sqrt_le_sqrt hprod
        rw [Real.sqrt_mul hu] at hsqrt
        have h1 := Real.sq_sqrt hu
        have h2 := Real.sq_sqrt hv
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    rw [hab]
    rcases hcase_c with hc | hc | hc
    · rw [hc] at hkey ⊢
      have hαβγ : (β + γ) * α ≤ β * γ := by linarith
      have h1 := helper β γ α hα (hc ▸ hc_le.2.1) (hc ▸ hc_le.2.2) hαβγ
      have hsub1 : α + β + γ - α = β + γ := by ring
      rw [hsub1]
      have hsub2 : β + γ - (α + β) = γ - α := by ring
      have hsub3 : β + γ - (α + γ) = β - α := by ring
      have hsub4 : β + γ - (β + γ) = 0 := by ring
      rw [hsub2, hsub3, hsub4, Real.sqrt_zero, add_zero, add_comm (Real.sqrt (γ - α))]
      exact h1
    · rw [hc] at hkey ⊢
      have hβα : (α + γ) * β ≤ α * γ := by linarith
      have h1 := helper α γ β hβ (hc ▸ hc_le.1) (hc ▸ hc_le.2.2) hβα
      have hsub1 : α + β + γ - β = α + γ := by ring
      rw [hsub1]
      have hsub2 : α + γ - (α + β) = γ - β := by ring
      have hsub3 : α + γ - (α + γ) = 0 := by ring
      have hsub4 : α + γ - (β + γ) = α - β := by ring
      rw [hsub2, hsub3, hsub4, Real.sqrt_zero, add_zero, add_comm (Real.sqrt (γ - β))]
      exact h1
    · rw [hc] at hkey ⊢
      have hγα : (α + β) * γ ≤ α * β := by linarith
      have h1 := helper α β γ hγ (hc ▸ hc_le.1) (hc ▸ hc_le.2.1) hγα
      have hsub1 : α + β + γ - γ = α + β := by ring
      rw [hsub1]
      have hsub2 : α + β - (α + β) = 0 := by ring
      have hsub3 : α + β - (α + γ) = β - γ := by ring
      have hsub4 : α + β - (β + γ) = α - γ := by ring
      rw [hsub2, hsub3, hsub4, Real.sqrt_zero, zero_add, add_comm (Real.sqrt (β - γ))]
      exact h1

theorem three_points_bound {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {d : Fin 3 → Fin 3 → ℝ} (hd : IsPseudometric d) :
    α * d 0 1 + β * d 0 2 + γ * d 1 2 ≤ ω α β γ * Cq d := by
  set ra : ℝ := (d 0 1 + d 0 2 - d 1 2) / 2
  set rb : ℝ := (d 0 1 + d 1 2 - d 0 2) / 2
  set rc : ℝ := (d 0 2 + d 1 2 - d 0 1) / 2
  have hra : 0 ≤ ra := by
    have := hd.triangle 1 0 2; rw [hd.symm 1 0] at this; dsimp only [ra]; linarith
  have hrb : 0 ≤ rb := by
    have := hd.triangle 0 1 2; dsimp only [rb]; linarith
  have hrc : 0 ≤ rc := by
    have := hd.triangle 0 2 1; rw [hd.symm 2 1] at this; dsimp only [rc]; linarith
  have hd01 : d 0 1 = ra + rb := by dsimp only [ra, rb]; ring
  have hd02 : d 0 2 = ra + rc := by dsimp only [ra, rc]; ring
  have hd12 : d 1 2 = rb + rc := by dsimp only [rb, rc]; ring
  set ca : ℝ := α + β
  set cb : ℝ := α + γ
  set cc : ℝ := β + γ
  set W : ℝ := ω α β γ
  have hWge := omega_ge_pair_sums hα hβ hγ
  have hW0 : 0 ≤ W := by linarith [hWge.1]
  have hLHS : α * d 0 1 + β * d 0 2 + γ * d 1 2 = ca * ra + cb * rb + cc * rc := by
    rw [hd01, hd02, hd12]; dsimp only [ca, cb, cc]; ring
  rw [hLHS]
  rcases eq_or_lt_of_le hra with hra0 | hrap
  · rw [← hra0, mul_zero, zero_add]
    have h12 : rb + rc ≤ Cq d := by rw [← hd12]; exact dist_le_Cq hd 1 2
    nlinarith [hWge.2.1, hWge.2.2]
  rcases eq_or_lt_of_le hrb with hrb0 | hrbp
  · rw [← hrb0, mul_zero, add_zero]
    have h02 : ra + rc ≤ Cq d := by rw [← hd02]; exact dist_le_Cq hd 0 2
    nlinarith [hWge.1, hWge.2.2]
  rcases eq_or_lt_of_le hrc with hrc0 | hrcp
  · rw [← hrc0, mul_zero, add_zero]
    have h01 : ra + rb ≤ Cq d := by rw [← hd01]; exact dist_le_Cq hd 0 1
    nlinarith [hWge.1, hWge.2.1]
  -- All three Gromov arms are strictly positive: evaluate `Cq d` at the optimal `w`
  set invSum : ℝ := 1 / ra + 1 / rb + 1 / rc
  have hinv_pos : 0 < invSum := by positivity
  set H : ℝ := 1 / invSum
  have hH_pos : 0 < H := by positivity
  let w : Fin 3 → ℝ := ![(1 - H / ra) / 2, (1 - H / rb) / 2, (1 - H / rc) / 2]
  have hw_prob : w ∈ probVec (Fin 3) := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : H / ra < 1 := by
        rw [div_lt_one hrap, show H = 1 / invSum from rfl, div_lt_iff₀ hinv_pos]
        have : 1 / ra < invSum := by dsimp only [invSum]; linarith [show (0 : ℝ) < 1 / rb by positivity, show (0 : ℝ) < 1 / rc by positivity]
        calc (1 : ℝ) = ra * (1 / ra) := by field_simp [hrap.ne']
          _ < ra * invSum := mul_lt_mul_of_pos_left this hrap
      have h2 : H / rb < 1 := by
        rw [div_lt_one hrbp, show H = 1 / invSum from rfl, div_lt_iff₀ hinv_pos]
        have : 1 / rb < invSum := by dsimp only [invSum]; linarith [show (0 : ℝ) < 1 / ra by positivity, show (0 : ℝ) < 1 / rc by positivity]
        calc (1 : ℝ) = rb * (1 / rb) := by field_simp [hrbp.ne']
          _ < rb * invSum := mul_lt_mul_of_pos_left this hrbp
      have h3 : H / rc < 1 := by
        rw [div_lt_one hrcp, show H = 1 / invSum from rfl, div_lt_iff₀ hinv_pos]
        have : 1 / rc < invSum := by dsimp only [invSum]; linarith [show (0 : ℝ) < 1 / ra by positivity, show (0 : ℝ) < 1 / rb by positivity]
        calc (1 : ℝ) = rc * (1 / rc) := by field_simp [hrcp.ne']
          _ < rc * invSum := mul_lt_mul_of_pos_left this hrcp
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> linarith
    · rw [Fin.sum_univ_three]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hHinv : H / ra + H / rb + H / rc = 1 := by
        dsimp only [H, invSum]; field_simp [hrap.ne', hrbp.ne', hrcp.ne']
      linarith
  have hCq_ge : ra + rb + rc - H ≤ Cq d := by
    have hle := le_Cq d hw_prob
    have hquad : 2 * ∑ u : Fin 3, ∑ v : Fin 3, w u * w v * d u v = ra + rb + rc - H := by
      simp only [Fin.sum_univ_three, hd.self_eq_zero, mul_zero, add_zero, zero_add,
        hd.symm 1 0, hd.symm 2 0, hd.symm 2 1, hd01, hd02, hd12, w,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hHinv : H * invSum = 1 := by dsimp only [H]; field_simp [hinv_pos.ne']
      dsimp only [invSum] at hHinv
      have h1 : H / ra + H / rb + H / rc = 1 := by
        field_simp [hrap.ne', hrbp.ne', hrcp.ne'] at hHinv ⊢; linarith
      field_simp [hrap.ne', hrbp.ne', hrcp.ne'] at h1 ⊢
      nlinarith
    linarith
  have hCS := cauchy_schwarz_three (sub_nonneg.mpr hWge.1) (sub_nonneg.mpr hWge.2.1)
    (sub_nonneg.mpr hWge.2.2) hrap hrbp hrcp
  have hsqW : W ≤ (Real.sqrt (W - ca) + Real.sqrt (W - cb) + Real.sqrt (W - cc)) ^ 2 := by
    have hrt := sqrt_omega_le_sum hα hβ hγ
    have hnn : 0 ≤ Real.sqrt (W - ca) + Real.sqrt (W - cb) + Real.sqrt (W - cc) := by positivity
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg W) hrt
    rw [← sq, ← sq, Real.sq_sqrt hW0] at hsq
    exact hsq
  have hWH : W * H ≤ (W - ca) * ra + (W - cb) * rb + (W - cc) * rc := by
    have h1 : W ≤ ((W - ca) * ra + (W - cb) * rb + (W - cc) * rc) * invSum := le_trans hsqW hCS
    have h2 : W * H = W / invSum := by dsimp only [H]; ring
    rw [h2, div_le_iff₀ hinv_pos]
    exact h1
  nlinarith

/-! ## Monotonicity of `ω` in all three arguments (direct corollary of Lemma 8.36) -/

theorem omega_mono {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hz₁ : 0 ≤ z₁)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    ω x₁ y₁ z₁ ≤ ω x₂ y₂ z₂ := by
  have hx₂ : 0 ≤ x₂ := le_trans hx₁ hx
  have hy₂ : 0 ≤ y₂ := le_trans hy₁ hy
  have hz₂ : 0 ≤ z₂ := le_trans hz₁ hz
  have hW₂_ge := omega_ge_pair_sums hx₂ hy₂ hz₂
  have hW₂_nn : 0 ≤ ω x₂ y₂ z₂ := by linarith [hW₂_ge.1]
  conv_lhs => unfold ω; dsimp only
  set a := max x₁ (max y₁ z₁)
  set c := min x₁ (min y₁ z₁)
  set b := x₁ + y₁ + z₁ - a - c
  have hab : a + b = x₁ + y₁ + z₁ - c := by dsimp only [b]; ring
  have hc_le : c ≤ x₁ ∧ c ≤ y₁ ∧ c ≤ z₁ :=
    ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hcase_c : c = x₁ ∨ c = y₁ ∨ c = z₁ := by
    dsimp only [c]
    rcases min_cases x₁ (min y₁ z₁) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · rcases min_cases y₁ z₁ with ⟨h', _⟩ | ⟨h', _⟩
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  split_ifs with hcond
  · have hsymm2 : a * b + b * c + c * a = x₁ * y₁ + y₁ * z₁ + z₁ * x₁ := by
      have ha_case : a = x₁ ∨ a = y₁ ∨ a = z₁ := by
        dsimp only [a]
        rcases max_cases x₁ (max y₁ z₁) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rcases max_cases y₁ z₁ with ⟨h', _⟩ | ⟨h', _⟩
          · exact Or.inr (Or.inl (h.trans h'))
          · exact Or.inr (Or.inr (h.trans h'))
      have hge : x₁ ≤ a ∧ y₁ ≤ a ∧ z₁ ≤ a :=
        ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
          le_trans (le_max_right _ _) (le_max_right _ _)⟩
      rcases ha_case with ha | ha | ha <;> rcases hcase_c with hc | hc | hc
      · have h1 : x₁ = y₁ := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
        have h2 : x₁ = z₁ := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
        dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · have h1 : y₁ = x₁ := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
        have h2 : y₁ = z₁ := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
        dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · have h1 : z₁ = x₁ := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
        have h2 : z₁ = y₁ := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
        dsimp only [b]; rw [ha, hc, ← h1, ← h2]; ring
    have hkey : x₁ * y₁ + y₁ * z₁ + z₁ * x₁ < 2 * c * (x₁ + y₁ + z₁ - c) := by
      have : a * b = x₁ * y₁ + y₁ * z₁ + z₁ * x₁ - c * (a + b) := by linarith
      rw [hab] at this hcond; linarith
    have hc_pos : 0 < c := by
      by_contra hle; push Not at hle
      have hc0 : c = 0 := le_antisymm hle (by rcases hcase_c with h | h | h <;> linarith)
      rw [hc0] at hkey; nlinarith
    have hx₁p : 0 < x₁ := lt_of_lt_of_le hc_pos hc_le.1
    have hy₁p : 0 < y₁ := lt_of_lt_of_le hc_pos hc_le.2.1
    have hz₁p : 0 < z₁ := lt_of_lt_of_le hc_pos hc_le.2.2
    set s := x₁ * y₁ + y₁ * z₁ + z₁ * x₁
    set d0 := x₁ * z₁ + y₁ * z₁ - x₁ * y₁
    set d1 := x₁ * y₁ + y₁ * z₁ - x₁ * z₁
    set d2 := x₁ * y₁ + x₁ * z₁ - y₁ * z₁
    have hspos : 0 < s := by positivity
    have hd0p : 0 < d0 := by
      rcases hcase_c with hc | hc | hc
      · nlinarith [hc_le.2.1, hc_le.2.2]
      · nlinarith [hc_le.1, hc_le.2.2]
      · rw [hc] at hkey; linarith
    have hd1p : 0 < d1 := by
      rcases hcase_c with hc | hc | hc
      · nlinarith [hc_le.2.1, hc_le.2.2]
      · rw [hc] at hkey; linarith
      · nlinarith [hc_le.1, hc_le.2.1]
    have hd2p : 0 < d2 := by
      rcases hcase_c with hc | hc | hc
      · rw [hc] at hkey; linarith
      · nlinarith [hc_le.1, hc_le.2.2]
      · nlinarith [hc_le.1, hc_le.2.1]
    let α : Fin 3 → ℝ := ![1 / d0, 1 / d1, 1 / d2]
    have hα : ∀ k, 0 ≤ α k := fun k => by fin_cases k <;> simp [α] <;> positivity
    have hd_pm : IsPseudometric (tripodD α) := tripodD_isPseudometric hα
    let M : ℝ := 1 / d0 + 1 / d1 + 1 / d2 - 1 / s
    set E : ℝ := x₁ * (1 / d0 + 1 / d1) + y₁ * (1 / d0 + 1 / d2) + z₁ * (1 / d1 + 1 / d2)
    have hM_eq : M = 4 * x₁ * y₁ * z₁ * E / s ^ 2 := by
      dsimp only [M, E]
      field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']
      dsimp only [s, d0, d1, d2]; ring
    have hMpos : 0 < M := by rw [hM_eq]; positivity
    have hCq : Cq (tripodD α) ≤ M := by
      refine Cq_le_of_quad_le hMpos.le fun w hw => ?_
      have hq := quad_pullback_tripod (id : Fin 3 → Fin 3) α hw
      simp only [id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton] at hq
      rw [hq]
      have hWsum : w 0 + w 1 + w 2 = 1 := by rw [← Fin.sum_univ_three]; exact hw.2
      have hdiff : M - 4 * (α 0 * w 0 * (1 - w 0) + α 1 * w 1 * (1 - w 1) + α 2 * w 2 * (1 - w 2)) =
          1 / d0 * ((1 - 2 * w 0) - d0 / s) ^ 2 +
          1 / d1 * ((1 - 2 * w 1) - d1 / s) ^ 2 +
          1 / d2 * ((1 - 2 * w 2) - d2 / s) ^ 2 := by
        have hw2 : w 2 = 1 - w 0 - w 1 := by linarith
        have hdsum : d0 + d1 + d2 = s := by dsimp only [s, d0, d1, d2]; ring
        rw [hw2]
        simp only [M, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']
        rw [← hdsum]; ring
      have hnn : 0 ≤ 1 / d0 * ((1 - 2 * w 0) - d0 / s) ^ 2 +
          1 / d1 * ((1 - 2 * w 1) - d1 / s) ^ 2 +
          1 / d2 * ((1 - 2 * w 2) - d2 / s) ^ 2 := by positivity
      linarith
    have hE_le : E ≤ x₂ * tripodD α 0 1 + y₂ * tripodD α 0 2 + z₂ * tripodD α 1 2 := by
      have h01 : tripodD α 0 1 = 1 / d0 + 1 / d1 := by simp [tripodD, α]
      have h02 : tripodD α 0 2 = 1 / d0 + 1 / d2 := by simp [tripodD, α]
      have h12 : tripodD α 1 2 = 1 / d1 + 1 / d2 := by simp [tripodD, α]
      rw [h01, h02, h12]; dsimp only [E]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
          (mul_le_mul_of_nonneg_right hy (by positivity)))
        (mul_le_mul_of_nonneg_right hz (by positivity))
    have h3 := three_points_bound hx₂ hy₂ hz₂ hd_pm
    have hprod : E ≤ ω x₂ y₂ z₂ * M :=
      le_trans (le_trans hE_le h3) (mul_le_mul_of_nonneg_left hCq hW₂_nn)
    rw [hM_eq] at hprod
    have hEpos : 0 < E := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * x₁ * y₁ * z₁)]
    have h1 : E * s ^ 2 ≤ ω x₂ y₂ z₂ * (4 * x₁ * y₁ * z₁) * E := by
      have hm := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ s ^ 2)
      have hmul : ω x₂ y₂ z₂ * (4 * x₁ * y₁ * z₁ * E / s ^ 2) * s ^ 2 =
          ω x₂ y₂ z₂ * (4 * x₁ * y₁ * z₁) * E := by field_simp [hspos.ne']
      linarith
    rw [mul_comm E (s ^ 2)] at h1
    exact le_of_mul_le_mul_right h1 hEpos
  · rw [hab]
    rcases hcase_c with hc | hc | hc
    · rw [hc]; linarith [hW₂_ge.2.2]
    · rw [hc]; linarith [hW₂_ge.2.1]
    · rw [hc]; linarith [hW₂_ge.1]

/-! ## Lemma 8.33: Twin reduction -/

section TwinReduction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Embedding of `Q = twinQuotGraph G T` into `V` sending `none` to a fixed twin `t ∈ T` and
`some ⟨x, hx⟩` to `x`. -/
def twinEmbed (T : Finset V) (t : V) : Option {v : V // v ∉ T} → V
  | none => t
  | some ⟨x, _⟩ => x

omit [Fintype V] [DecidableEq V] in
theorem twinEmbed_injective {T : Finset V} {t : V} (ht : t ∈ T) :
    Function.Injective (twinEmbed T t) := by
  rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
  · rfl
  · dsimp only [twinEmbed] at h; exact absurd (h ▸ ht) hb
  · dsimp only [twinEmbed] at h; exact absurd (h.symm ▸ ht) ha
  · dsimp only [twinEmbed] at h; exact congrArg some (Subtype.ext h)

/-- Pullback along an injection decreases `Cq`. -/
theorem Cq_pullback_le {U : Type} [Fintype U] [DecidableEq U]
    {f : U → V} (hf : Function.Injective f) {d : V → V → ℝ} (hd : IsPseudometric d) :
    Cq (fun a b => d (f a) (f b)) ≤ Cq d := by
  refine Cq_le_of_quad_le (Cq_nonneg hd.nonneg) fun w hw => ?_
  -- Pushforward probability vector `w'` on `V`
  let w' : V → ℝ := fun v => if h : ∃ a : U, f a = v then w (Classical.choose h) else 0
  have hw' : w' ∈ probVec V := by
    refine ⟨fun v => by dsimp only [w']; split_ifs; exact hw.1 _; exact le_rfl, ?_⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => ∃ a : U, f a = v)]
    have h0 : ∑ v ∈ Finset.univ.filter (fun v : V => ¬ ∃ a : U, f a = v), w' v = 0 :=
      Finset.sum_eq_zero fun v hv => by dsimp only [w']; exact dite_eq_right (Finset.mem_filter.mp hv).2
    rw [h0, add_zero]
    have himg : Finset.univ.filter (fun v : V => ∃ a : U, f a = v) = Finset.univ.image f := by
      ext v; simp
    rw [himg, Finset.sum_image (fun a _ b _ h => hf h)]
    have heq : ∀ a : U, w' (f a) = w a := fun a => by
      dsimp only [w']
      have hex : ∃ a' : U, f a' = f a := ⟨a, rfl⟩
      rw [dite_eq_left hex, hf (Classical.choose_spec hex)]
    simp_rw [heq]; exact hw.2
  have hquad : ∑ a : U, ∑ b : U, w a * w b * d (f a) (f b) =
      ∑ u : V, ∑ v : V, w' u * w' v * d u v := by
    have heq : ∀ a : U, w' (f a) = w a := fun a => by
      dsimp only [w']
      have hex : ∃ a' : U, f a' = f a := ⟨a, rfl⟩
      rw [dite_eq_left hex, hf (Classical.choose_spec hex)]
    have hzero : ∀ v : V, (¬ ∃ a : U, f a = v) → w' v = 0 := fun v hv => by
      dsimp only [w']; exact dite_eq_right hv
    have hinner : ∀ u : V, ∑ v : V, w' u * w' v * d u v =
        ∑ b : U, w' u * w b * d u (f b) := fun u => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => ∃ b : U, f b = v)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v : V => ¬ ∃ b : U, f b = v), w' u * w' v * d u v = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [hzero v (Finset.mem_filter.mp hv).2, mul_zero, zero_mul]
      rw [h0, add_zero]
      have himg : Finset.univ.filter (fun v : V => ∃ b : U, f b = v) = Finset.univ.image f := by
        ext v; simp
      rw [himg, Finset.sum_image (fun a _ b _ h => hf h)]
      exact Finset.sum_congr rfl fun b _ => by rw [heq b]
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V => ∃ a : U, f a = u)]
    have h0 : ∑ u ∈ Finset.univ.filter (fun u : V => ¬ ∃ a : U, f a = u),
        ∑ b : U, w' u * w b * d u (f b) = 0 :=
      Finset.sum_eq_zero fun u hu =>
        Finset.sum_eq_zero fun b _ => by rw [hzero u (Finset.mem_filter.mp hu).2, zero_mul, zero_mul]
    rw [h0, add_zero]
    have himg : Finset.univ.filter (fun u : V => ∃ a : U, f a = u) = Finset.univ.image f := by
      ext u; simp
    rw [himg, Finset.sum_image (fun a _ b _ h => hf h)]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [heq a]).symm
  rw [hquad]; exact le_Cq d hw'

theorem weightedEdgeSum_twin_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    (w d : V → V → ℝ) (T : Finset V)
    (hT : T.Nonempty) (hw_sym : ∀ u v, w u v = w v u) (hd_sym : ∀ u v, d u v = d v u)
    (hIndep : ∀ t ∈ T, ∀ t' ∈ T, ¬ G.Adj t t')
    (hSameN : ∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x ↔ G.Adj t' x)
    (hSameW : ∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x → w t x = w t' x) :
    let _ : DecidableRel (twinQuotGraph G T).Adj := Classical.decRel _
    ∑ t ∈ T, weightedEdgeSum (twinQuotGraph G T) (twinQuotWeight w T)
        (fun a b => d (twinEmbed T t a) (twinEmbed T t b)) =
      (T.card : ℝ) * weightedEdgeSum G w d := by
  classical
  dsimp only
  let Q := twinQuotGraph G T
  let wQ := twinQuotWeight w T
  have hchoose_none : ∀ (x : {v : V // v ∉ T}) (hex : ∃ y : {v : V // v ∉ T}, s(none, some x) = s(none, some y)),
      Classical.choose hex = x := fun x hex => by
    have hsp := Classical.choose_spec hex
    rw [Sym2.eq_iff] at hsp
    rcases hsp with ⟨_, h⟩ | ⟨h, _⟩
    · exact (Option.some_injective _ h).symm
    · exact absurd h (by simp)
  have hchoose_swap : ∀ (x : {v : V // v ∉ T}) (hex : ∃ y : {v : V // v ∉ T}, s(some x, none) = s(none, some y)),
      Classical.choose hex = x := fun x hex => by
    have hsp := Classical.choose_spec hex
    rw [Sym2.eq_iff] at hsp
    rcases hsp with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by simp)
    · exact (Option.some_injective _ h).symm
  have hQ_split : ∀ t ∈ T,
      weightedEdgeSum Q wQ (fun a b => d (twinEmbed T t a) (twinEmbed T t b)) =
      (∑ e ∈ G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∉ T),
          Sym2.lift ⟨fun u v => w u v * d u v, fun u v => by dsimp; rw [hw_sym u v, hd_sym u v]⟩ e) +
      (T.card : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : V => x ∉ T ∧ G.Adj t x), w t x * d t x := by
    intro t ht
    unfold weightedEdgeSum
    rw [← Finset.sum_filter_add_sum_filter_not Q.edgeFinset (fun e => (none : Option {v : V // v ∉ T}) ∉ e)]
    congr 1
    · refine Finset.sum_bij
        (fun e _ => e.map (twinEmbed T t))
        (fun e he => by
          obtain ⟨heQ, hno⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | h a b =>
            cases a with
            | none => exact absurd (by simp) hno
            | some x =>
              cases b with
              | none => exact absurd (by simp) hno
              | some y =>
                have hadj : G.Adj x.1 y.1 := SimpleGraph.mem_edgeFinset.mp heQ
                refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
                intro u hu
                simp only [Sym2.map_mk, twinEmbed, Sym2.mem_iff] at hu
                rcases hu with rfl | rfl
                · exact x.2
                · exact y.2)
        (fun e₁ _ e₂ _ h => by
          have hinj := twinEmbed_injective ht
          induction e₁ using Sym2.ind with
          | h a₁ b₁ =>
            induction e₂ using Sym2.ind with
            | h a₂ b₂ =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨hinj h1, hinj h2⟩
              · exact Or.inr ⟨hinj h1, hinj h2⟩)
        (fun eG heG => by
          obtain ⟨heG', hout⟩ := Finset.mem_filter.mp heG
          induction eG using Sym2.ind with
          | h u v =>
            have hu : u ∉ T := hout u (by simp)
            have hv : v ∉ T := hout v (by simp)
            have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG'
            refine ⟨s(some ⟨u, hu⟩, some ⟨v, hv⟩),
              Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp⟩, by simp [twinEmbed]⟩)
        (fun e he => by
          obtain ⟨_, hno⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | h a b =>
            cases a with
            | none => exact absurd (by simp) hno
            | some x =>
              cases b with
              | none => exact absurd (by simp) hno
              | some y =>
                simp only [Sym2.lift_mk, Sym2.map_mk, wQ, twinQuotWeight, twinEmbed,
                  hw_sym x.1 y.1, hd_sym x.1 y.1]
                ring)
    · rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun e _ =>
          if h : ∃ x : {v : V // v ∉ T}, e = s(none, some x) then (Classical.choose h).1 else t)
        (fun e he => by
          obtain ⟨heQ, hmem⟩ := Finset.mem_filter.mp he
          push Not at hmem
          induction e using Sym2.ind with
          | h a b =>
            cases a with
            | none =>
              cases b with
              | none => exact absurd (SimpleGraph.mem_edgeFinset.mp heQ) (by simp [Q, twinQuotGraph])
              | some x =>
                have hex : ∃ y : {v : V // v ∉ T}, s(none, some x) = s(none, some y) := ⟨x, rfl⟩
                rw [dite_eq_left hex, hchoose_none x hex]
                obtain ⟨t', ht', ht'x⟩ := SimpleGraph.mem_edgeFinset.mp heQ
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (hSameN t ht t' ht' x.1).mpr ht'x⟩
            | some x =>
              cases b with
              | none =>
                have hex : ∃ y : {v : V // v ∉ T}, s(some x, none) = s(none, some y) := ⟨x, Sym2.eq_swap⟩
                rw [dite_eq_left hex, hchoose_swap x hex]
                obtain ⟨t', ht', hxt'⟩ := SimpleGraph.mem_edgeFinset.mp heQ
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (hSameN t ht t' ht' x.1).mpr hxt'.symm⟩
              | some y =>
                simp only [Sym2.mem_iff, reduceCtorEq, or_self] at hmem)
        (fun e₁ he₁ e₂ he₂ heq => by
          have hex : ∀ e ∈ Q.edgeFinset.filter (fun e => ¬ (none : Option {v : V // v ∉ T}) ∉ e),
              ∃ x : {v : V // v ∉ T}, e = s(none, some x) := fun e he => by
            obtain ⟨heQ, hmem⟩ := Finset.mem_filter.mp he
            push Not at hmem
            induction e using Sym2.ind with
            | h a b =>
              cases a with
              | none =>
                cases b with
                | none => exact absurd (SimpleGraph.mem_edgeFinset.mp heQ) (by simp [Q, twinQuotGraph])
                | some x => exact ⟨x, rfl⟩
              | some x =>
                cases b with
                | none => exact ⟨x, Sym2.eq_swap⟩
                | some y => simp at hmem
          have h1 := hex e₁ he₁
          have h2 := hex e₂ he₂
          rw [dite_eq_left h1, dite_eq_left h2] at heq
          rw [Classical.choose_spec h1, Classical.choose_spec h2, Subtype.ext heq])
        (fun x hx => by
          obtain ⟨_, hxT, htx⟩ := Finset.mem_filter.mp hx
          refine ⟨s(none, some ⟨x, hxT⟩), Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr ⟨t, ht, htx⟩, by simp⟩, ?_⟩
          have hex : ∃ y : {v : V // v ∉ T}, s(none, some ⟨x, hxT⟩) = s(none, some y) := ⟨⟨x, hxT⟩, rfl⟩
          rw [dite_eq_left hex, hchoose_none ⟨x, hxT⟩ hex])
        (fun e he => by
          obtain ⟨heQ, hmem⟩ := Finset.mem_filter.mp he
          push Not at hmem
          induction e using Sym2.ind with
          | h a b =>
            cases a with
            | none =>
              cases b with
              | none => exact absurd (SimpleGraph.mem_edgeFinset.mp heQ) (by simp [Q, twinQuotGraph])
              | some x =>
                have hex : ∃ y : {v : V // v ∉ T}, s(none, some x) = s(none, some y) := ⟨x, rfl⟩
                rw [dite_eq_left hex, hchoose_none x hex]
                obtain ⟨t', ht', ht'x⟩ := SimpleGraph.mem_edgeFinset.mp heQ
                have htx : G.Adj t x.1 := (hSameN t ht t' ht' x.1).mpr ht'x
                simp only [Sym2.lift_mk, wQ, twinQuotWeight, twinEmbed, hd_sym x.1 t]
                have hw1 : ∑ t'' ∈ T, w t'' x.1 = (T.card : ℝ) * w t x.1 := by
                  trans ∑ _t'' ∈ T, w t x.1
                  · exact Finset.sum_congr rfl fun t'' ht'' => (hSameW t ht t'' ht'' x.1 htx).symm
                  · rw [Finset.sum_const, nsmul_eq_mul]
                have hw2 : ∑ t'' ∈ T, w x.1 t'' = (T.card : ℝ) * w t x.1 := by
                  simp_rw [hw_sym x.1]; exact hw1
                rw [hw1, hw2]; ring
            | some x =>
              cases b with
              | none =>
                have hex : ∃ y : {v : V // v ∉ T}, s(some x, none) = s(none, some y) := ⟨x, Sym2.eq_swap⟩
                rw [dite_eq_left hex, hchoose_swap x hex]
                obtain ⟨t', ht', hxt'⟩ := SimpleGraph.mem_edgeFinset.mp heQ
                have htx : G.Adj t x.1 := (hSameN t ht t' ht' x.1).mpr hxt'.symm
                simp only [Sym2.lift_mk, wQ, twinQuotWeight, twinEmbed, hd_sym x.1 t]
                have hw1 : ∑ t'' ∈ T, w t'' x.1 = (T.card : ℝ) * w t x.1 := by
                  trans ∑ _t'' ∈ T, w t x.1
                  · exact Finset.sum_congr rfl fun t'' ht'' => (hSameW t ht t'' ht'' x.1 htx).symm
                  · rw [Finset.sum_const, nsmul_eq_mul]
                have hw2 : ∑ t'' ∈ T, w x.1 t'' = (T.card : ℝ) * w t x.1 := by
                  simp_rw [hw_sym x.1]; exact hw1
                rw [hw1, hw2]; ring
              | some y => simp at hmem)
  -- Sum `hQ_split` over `t ∈ T` and compare with `(T.card : ℝ) * weightedEdgeSum G w d`
  rw [Finset.sum_congr rfl hQ_split, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [← mul_add]
  congr 1
  -- Show `weightedEdgeSum G w d = outside_T + ∑ t ∈ T, ∑ x ∉ T with G.Adj t x, w t x * d t x`
  symm
  unfold weightedEdgeSum
  rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e => ∀ u ∈ e, u ∉ T)]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | h u v => simp only [Sym2.lift_mk, hw_sym v u, hd_sym v u]; ring
  · -- Remaining edges of `G` have one endpoint in `T` and one outside `T` (since `T` is independent)
    have hsig : ∑ t ∈ T, ∑ x ∈ Finset.univ.filter (fun x : V => x ∉ T ∧ G.Adj t x), w t x * d t x =
        ∑ p ∈ T.sigma (fun t => Finset.univ.filter (fun x : V => x ∉ T ∧ G.Adj t x)),
          w p.1 p.2 * d p.1 p.2 :=
      (Finset.sum_sigma T (fun t => Finset.univ.filter (fun x : V => x ∉ T ∧ G.Adj t x))
        (fun p => w p.1 p.2 * d p.1 p.2)).symm
    rw [hsig]
    refine Finset.sum_bij
      (fun e _ =>
        if h : ∃ p : (t : V) × V, p.1 ∈ T ∧ p.2 ∉ T ∧ e = s(p.1, p.2) then Classical.choose h
        else ⟨hT.choose, hT.choose⟩)
      (fun e he => by
        obtain ⟨heG, hmeet⟩ := Finset.mem_filter.mp he
        push Not at hmeet
        obtain ⟨t, ht_mem, htT⟩ := hmeet
        induction e using Sym2.ind with
        | h u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
          simp only [Sym2.mem_iff] at ht_mem
          have hex : ∃ p : (t : V) × V, p.1 ∈ T ∧ p.2 ∉ T ∧ s(u, v) = s(p.1, p.2) := by
            rcases ht_mem with rfl | rfl
            · exact ⟨⟨t, v⟩, htT, fun hvT => hIndep t htT v hvT hadj, rfl⟩
            · exact ⟨⟨t, u⟩, htT, fun huT => hIndep u huT t htT hadj, Sym2.eq_swap⟩
          rw [dite_eq_left hex]
          obtain ⟨hp1, hp2, hpeq⟩ := Classical.choose_spec hex
          have hadj' : G.Adj (Classical.choose hex).1 (Classical.choose hex).2 := by
            have := SimpleGraph.mem_edgeFinset.mp heG
            rw [hpeq] at this; exact this
          exact Finset.mem_sigma.mpr ⟨hp1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2, hadj'⟩⟩)
      (fun e₁ he₁ e₂ he₂ heq => by
        have hex : ∀ e ∈ G.edgeFinset.filter (fun e => ¬ ∀ u ∈ e, u ∉ T),
            ∃ p : (t : V) × V, p.1 ∈ T ∧ p.2 ∉ T ∧ e = s(p.1, p.2) := fun e he => by
          obtain ⟨heG, hmeet⟩ := Finset.mem_filter.mp he
          push Not at hmeet
          obtain ⟨t, ht_mem, htT⟩ := hmeet
          induction e using Sym2.ind with
          | h u v =>
            have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
            simp only [Sym2.mem_iff] at ht_mem
            rcases ht_mem with rfl | rfl
            · exact ⟨⟨t, v⟩, htT, fun hvT => hIndep t htT v hvT hadj, rfl⟩
            · exact ⟨⟨t, u⟩, htT, fun huT => hIndep u huT t htT hadj, Sym2.eq_swap⟩
        have h1 := hex e₁ he₁
        have h2 := hex e₂ he₂
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        rw [(Classical.choose_spec h1).2.2, (Classical.choose_spec h2).2.2, heq])
      (fun p hp => by
        obtain ⟨htT, hx⟩ := Finset.mem_sigma.mp hp
        obtain ⟨_, hxT, htx⟩ := Finset.mem_filter.mp hx
        refine ⟨s(p.1, p.2), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr htx,
          fun hall => hall p.1 (by simp) htT⟩, ?_⟩
        have hex : ∃ q : (t : V) × V, q.1 ∈ T ∧ q.2 ∉ T ∧ s(p.1, p.2) = s(q.1, q.2) :=
          ⟨p, htT, hxT, rfl⟩
        rw [dite_eq_left hex]
        obtain ⟨hq1, hq2, hqeq⟩ := Classical.choose_spec hex
        rw [Sym2.eq_iff] at hqeq
        rcases hqeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sigma.ext h1.symm (heq_of_eq h2.symm)
        · exact absurd (h1 ▸ htT) hq2)
      (fun e he => by
        obtain ⟨heG, hmeet⟩ := Finset.mem_filter.mp he
        push Not at hmeet
        obtain ⟨t, ht_mem, htT⟩ := hmeet
        induction e using Sym2.ind with
        | h u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
          simp only [Sym2.mem_iff] at ht_mem
          have hex : ∃ p : (t : V) × V, p.1 ∈ T ∧ p.2 ∉ T ∧ s(u, v) = s(p.1, p.2) := by
            rcases ht_mem with rfl | rfl
            · exact ⟨⟨t, v⟩, htT, fun hvT => hIndep t htT v hvT hadj, rfl⟩
            · exact ⟨⟨t, u⟩, htT, fun huT => hIndep u huT t htT hadj, Sym2.eq_swap⟩
          rw [dite_eq_left hex]
          obtain ⟨_, _, hpeq⟩ := Classical.choose_spec hex
          rw [Sym2.eq_iff] at hpeq
          simp only [Sym2.lift_mk]
          rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, hw_sym v u, hd_sym v u]; ring
          · rw [← h1, ← h2, hw_sym v u, hd_sym v u]; ring)

theorem weightedL_twin_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (T : Finset V) (hT : T.Nonempty)
    (hw_sym : ∀ u v, w u v = w v u)
    (hIndep : ∀ t ∈ T, ∀ t' ∈ T, ¬ G.Adj t t')
    (hSameN : ∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x ↔ G.Adj t' x)
    (hSameW : ∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x → w t x = w t' x) :
    let _ : DecidableRel (twinQuotGraph G T).Adj := Classical.decRel _
    weightedL (twinQuotGraph G T) (twinQuotWeight w T) ≤ weightedL G w := by
  classical
  let Q := twinQuotGraph G T
  let wQ := twinQuotWeight w T
  unfold weightedL
  refine Finset.sup'_le _ _ fun πQ _ => ?_
  let π : V → Fin 3 := fun v => if hv : v ∈ T then πQ none else πQ (some ⟨v, hv⟩)
  have hcross : ∀ i j : Fin 3, weightedCross Q wQ πQ i j = weightedCross G w π i j := by
    intro i j
    let dQ : Option {v : V // v ∉ T} → Option {v : V // v ∉ T} → ℝ :=
      fun a b => if s(πQ a, πQ b) = s(i, j) then 1 else 0
    let dG : V → V → ℝ := fun u v => if s(π u, π v) = s(i, j) then 1 else 0
    have hdG_sym : ∀ u v, dG u v = dG v u := fun u v => by
      dsimp only [dG]; rw [Sym2.eq_swap]
    have hwcQ : weightedCross Q wQ πQ i j = weightedEdgeSum Q wQ dQ := by
      unfold weightedCross weightedEdgeSum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | h a b =>
        simp only [Sym2.lift_mk, Sym2.map_mk, dQ, Sym2.eq_swap (a := πQ b)]
        by_cases h : s(πQ a, πQ b) = s(i, j)
        · simp [h]
        · simp [h]
    have hwcG : weightedCross G w π i j = weightedEdgeSum G w dG := by
      unfold weightedCross weightedEdgeSum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | h u v =>
        simp only [Sym2.lift_mk, Sym2.map_mk, dG, Sym2.eq_swap (a := π v)]
        by_cases h : s(π u, π v) = s(i, j)
        · simp [h]
        · simp [h]
    rw [hwcQ, hwcG]
    have hd_emb : ∀ t ∈ T,
        (fun a b => dG (twinEmbed T t a) (twinEmbed T t b)) = dQ := by
      intro t ht; funext a b
      cases a with
      | none =>
        cases b with
        | none => simp [dG, dQ, π, twinEmbed, ht]
        | some x => simp [dG, dQ, π, twinEmbed, ht, x.2]
      | some x =>
        cases b with
        | none => simp [dG, dQ, π, twinEmbed, ht, x.2]
        | some y => simp [dG, dQ, π, twinEmbed, x.2, y.2]
    have havg := weightedEdgeSum_twin_avg G w dG T hT hw_sym hdG_sym hIndep hSameN hSameW
    dsimp only at havg
    have hsum_eq : ∑ t ∈ T, weightedEdgeSum Q wQ (fun a b => dG (twinEmbed T t a) (twinEmbed T t b)) =
        (T.card : ℝ) * weightedEdgeSum Q wQ dQ := by
      trans ∑ _t ∈ T, weightedEdgeSum Q wQ dQ
      · exact Finset.sum_congr rfl fun t ht => by rw [hd_emb t ht]
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq] at havg
    have hTpos : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
    exact mul_left_cancel₀ hTpos havg
  rw [hcross 0 1, hcross 0 2, hcross 1 2]
  exact Finset.le_sup'
    (fun π' : V → Fin 3 => ω (weightedCross G w π' 0 1) (weightedCross G w π' 0 2) (weightedCross G w π' 1 2))
    (Finset.mem_univ π)

theorem weightedL_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw_nn : ∀ u v, G.Adj u v → 0 ≤ w u v) : 0 ≤ weightedL G w := by
  have hcw_nn : ∀ (π : V → Fin 3) (i j : Fin 3), 0 ≤ weightedCross G w π i j := fun π i j => by
    unfold weightedCross
    refine Finset.sum_nonneg fun e he => ?_
    have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
    induction e using Sym2.ind with
    | h u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      simp only [Sym2.lift_mk]
      linarith [hw_nn u v huv, hw_nn v u huv.symm]
  have h0 := omega_ge_pair_sums (hcw_nn (fun _ => 0) 0 1) (hcw_nn (fun _ => 0) 0 2)
    (hcw_nn (fun _ => 0) 1 2)
  have hω0 : 0 ≤ ω (weightedCross G w (fun _ => 0) 0 1) (weightedCross G w (fun _ => 0) 0 2)
      (weightedCross G w (fun _ => 0) 1 2) := by
    linarith [h0.1, hcw_nn (fun _ => 0) 0 1, hcw_nn (fun _ => 0) 0 2]
  exact le_trans hω0 (Finset.le_sup'
    (fun π : V → Fin 3 => ω (weightedCross G w π 0 1) (weightedCross G w π 0 2) (weightedCross G w π 1 2))
    (Finset.mem_univ (fun _ => 0)))

theorem twin_transfer (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (T : Finset V) (hT : T.Nonempty)
    (hw_sym : ∀ u v, w u v = w v u) (hw_nn : ∀ u v, G.Adj u v → 0 ≤ w u v)
    (hIndep : ∀ t ∈ T, ∀ t' ∈ T, ¬ G.Adj t t')
    (hSameN : ∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x ↔ G.Adj t' x)
    (hSameW : ∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x → w t x = w t' x)
    {d : V → V → ℝ} (hd : IsPseudometric d)
    (hQ : let _ : DecidableRel (twinQuotGraph G T).Adj := Classical.decRel _
      ∀ t ∈ T, weightedEdgeSum (twinQuotGraph G T) (twinQuotWeight w T)
        (fun a b => d (twinEmbed T t a) (twinEmbed T t b)) ≤
        weightedL (twinQuotGraph G T) (twinQuotWeight w T) *
          Cq (fun a b => d (twinEmbed T t a) (twinEmbed T t b))) :
    weightedEdgeSum G w d ≤ weightedL G w * Cq d := by
  classical
  let Q := twinQuotGraph G T
  let wQ := twinQuotWeight w T
  have hwQ_nn : ∀ a b, Q.Adj a b → 0 ≤ wQ a b := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact absurd hab (by simp [Q, twinQuotGraph])
      | some x =>
        obtain ⟨t, ht, htx⟩ := hab
        refine Finset.sum_nonneg fun t' ht' => hw_nn t' x.1 ((hSameN t ht t' ht' x.1).mp htx)
    | some x =>
      cases b with
      | none =>
        obtain ⟨t, ht, hxt⟩ := hab
        refine Finset.sum_nonneg fun t' ht' => hw_nn x.1 t' ((hSameN t ht t' ht' x.1).mp hxt.symm).symm
      | some y => exact hw_nn x.1 y.1 hab
  have hLQ_nn : 0 ≤ weightedL Q wQ := weightedL_nonneg Q wQ hwQ_nn
  have hLQ_le : weightedL Q wQ ≤ weightedL G w :=
    weightedL_twin_le G w T hT hw_sym hIndep hSameN hSameW
  have havg := weightedEdgeSum_twin_avg G w d T hT hw_sym hd.symm hIndep hSameN hSameW
  dsimp only at havg
  have hsum_le : ∑ t ∈ T, weightedEdgeSum Q wQ (fun a b => d (twinEmbed T t a) (twinEmbed T t b)) ≤
      (T.card : ℝ) * (weightedL G w * Cq d) := by
    calc ∑ t ∈ T, weightedEdgeSum Q wQ (fun a b => d (twinEmbed T t a) (twinEmbed T t b))
        ≤ ∑ _t ∈ T, weightedL G w * Cq d := by
          refine Finset.sum_le_sum fun t ht => ?_
          have h1 := hQ t ht
          have h2 : Cq (fun a b => d (twinEmbed T t a) (twinEmbed T t b)) ≤ Cq d :=
            Cq_pullback_le (twinEmbed_injective ht) hd
          calc weightedEdgeSum Q wQ (fun a b => d (twinEmbed T t a) (twinEmbed T t b))
              ≤ weightedL Q wQ * Cq (fun a b => d (twinEmbed T t a) (twinEmbed T t b)) := h1
            _ ≤ weightedL Q wQ * Cq d := mul_le_mul_of_nonneg_left h2 hLQ_nn
            _ ≤ weightedL G w * Cq d := mul_le_mul_of_nonneg_right hLQ_le (Cq_nonneg hd.nonneg)
      _ = (T.card : ℝ) * (weightedL G w * Cq d) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [havg] at hsum_le
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  exact le_of_mul_le_mul_left hsum_le hTpos

end TwinReduction

end CapsetPaper.PartII.Random

namespace CapsetPaper.PartII

open Random

/-- **Lemma 8.36** (Three points). -/
theorem lemma_8_36 : Lemma_8_36 := fun _ _ _ hα hβ hγ _ hd =>
  three_points_bound hα hβ hγ hd

/-- **Lemma 8.33** (Twin reduction). -/
theorem lemma_8_33 : Lemma_8_33 := by
  intro V _ _ G _ w T hT hw_sym hw_nn hIndep hSameN hSameW
  dsimp only
  refine ⟨fun hQ d hd => ?_, fun hQ d hd hP => ?_, fun hQ d hcat => ?_⟩
  · refine twin_transfer G w T hT hw_sym hw_nn hIndep hSameN hSameW hd fun t _ => hQ _ ?_
    exact
      { self_eq_zero := fun a => hd.self_eq_zero (twinEmbed T t a)
        symm := fun a b => hd.symm (twinEmbed T t a) (twinEmbed T t b)
        triangle := fun a b c => hd.triangle (twinEmbed T t a) (twinEmbed T t b) (twinEmbed T t c) }
  · refine twin_transfer G w T hT hw_sym hw_nn hIndep hSameN hSameW hd fun t _ => hQ _ ?_ ?_
    · exact
        { self_eq_zero := fun a => hd.self_eq_zero (twinEmbed T t a)
          symm := fun a b => hd.symm (twinEmbed T t a) (twinEmbed T t b)
          triangle := fun a b c => hd.triangle (twinEmbed T t a) (twinEmbed T t b) (twinEmbed T t c) }
    · exact fun a b c e => hP (twinEmbed T t a) (twinEmbed T t b) (twinEmbed T t c) (twinEmbed T t e)
  · obtain ⟨Y, hY, hCAT, x, hx⟩ := hcat
    have hd : IsPseudometric d :=
      { self_eq_zero := fun u => by rw [hx, dist_self]
        symm := fun u v => by rw [hx, hx, dist_comm]
        triangle := fun u v z => by rw [hx, hx, hx]; exact dist_triangle (x u) (x v) (x z) }
    refine twin_transfer G w T hT hw_sym hw_nn hIndep hSameN hSameW hd fun t _ => hQ _ ?_
    exact ⟨Y, hY, hCAT, fun a => x (twinEmbed T t a), fun a b => hx (twinEmbed T t a) (twinEmbed T t b)⟩

end CapsetPaper.PartII

