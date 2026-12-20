module

public import CapsetPaper.PartII.KsDecomp.PtolemyJ73Defs

/-!
# Lemmas 8.45 and 8.46: Three-by-three matrix inequality and balanced six-point Ptolemaic lemma

Proves:
* `CapsetPaper.PartII.lemma_ks_mat33 : Lemma_Ks_Mat33` (Lemma 8.45)
* `CapsetPaper.PartII.lemma_ks_sixPtPtolemy : Lemma_Ks_SixPtPtolemy` (Lemma 8.46)
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators CapsetPaper CapsetPaper.PartII

/-! ## Elementary helpers for Lemma 8.45 -/

/-- Positive part `t₊ = max 0 t`. -/
def posPart (t : ℝ) : ℝ := max 0 t

theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_left 0 t

theorem posPart_sq_add (s : ℝ) : posPart (1 - s) ^ 2 + posPart (s - 1) ^ 2 = (1 - s) ^ 2 := by
  dsimp only [posPart]
  rcases le_total s 1 with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

theorem posPart_sub_neg (t : ℝ) : posPart t - posPart (-t) = t := by
  dsimp only [posPart]
  rcases le_total 0 t with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem two_sq_ge_posPart {e t : ℝ} (he : 0 ≤ e) :
    0 ≤ 2 * e ^ 2 - 2 * t * e + posPart t ^ 2 / 2 ∧
    (2 * e ^ 2 - 2 * t * e + posPart t ^ 2 / 2 = 0 → e = posPart t / 2) := by
  dsimp only [posPart]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht]
    have hid : 2 * e ^ 2 - 2 * t * e + t ^ 2 / 2 = 2 * (e - t / 2) ^ 2 := by ring
    rw [hid]
    exact ⟨by positivity, fun h => by nlinarith [sq_nonneg (e - t / 2)]⟩
  · rw [max_eq_left ht]
    have hnn : 0 ≤ 2 * e ^ 2 - 2 * t * e + 0 ^ 2 / 2 := by nlinarith
    refine ⟨hnn, fun h => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; nlinarith [sq_nonneg e]
    · have ht_lt : t < 0 := lt_of_le_of_ne ht ht0
      nlinarith [sq_nonneg e]

/-- Every triple `(x 0, x 1, x 2)` in `[0, M]` satisfies `∑ x_i² ≤ 2 M² + (∑ x_i - 2 M)²`. -/
theorem sum_sq_three_le {a b c M : ℝ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 2 * M ^ 2 + (a + b + c - 2 * M) ^ 2 := by
  have hid : 2 * M ^ 2 + (a + b + c - 2 * M) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) =
      2 * (M - c) * (2 * M - a - b) + 2 * (M - a) * (M - b) := by ring
  nlinarith

/-- Sorting a function `f : Fin 3 → ℝ` into nondecreasing order via an `Equiv.Perm (Fin 3)`. -/
theorem exists_sort_perm3 (f : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  let p012 : Equiv.Perm (Fin 3) := 1
  let p021 : Equiv.Perm (Fin 3) :=
    { toFun := ![0, 2, 1], invFun := ![0, 2, 1], left_inv := fun k => by fin_cases k <;> rfl, right_inv := fun k => by fin_cases k <;> rfl }
  let p102 : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 0, 2], invFun := ![1, 0, 2], left_inv := fun k => by fin_cases k <;> rfl, right_inv := fun k => by fin_cases k <;> rfl }
  let p120 : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0], invFun := ![2, 0, 1], left_inv := fun k => by fin_cases k <;> rfl, right_inv := fun k => by fin_cases k <;> rfl }
  let p201 : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1], invFun := ![1, 2, 0], left_inv := fun k => by fin_cases k <;> rfl, right_inv := fun k => by fin_cases k <;> rfl }
  let p210 : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 1, 0], invFun := ![2, 1, 0], left_inv := fun k => by fin_cases k <;> rfl, right_inv := fun k => by fin_cases k <;> rfl }
  rcases le_total (f 0) (f 1) with h01 | h10 <;>
  rcases le_total (f 1) (f 2) with h12 | h21 <;>
  rcases le_total (f 0) (f 2) with h02 | h20
  · exact ⟨p012, h01, h12⟩
  · exact ⟨p012, h01, h12⟩
  · exact ⟨p021, h02, h21⟩
  · exact ⟨p201, h20, h01⟩
  · exact ⟨p102, h10, h02⟩
  · exact ⟨p120, h12, h20⟩
  · exact ⟨p210, h21, h10⟩
  · exact ⟨p210, h21, h10⟩

/-- Core `Δ ≥ 4 δ²` inequality for sorted `u, v : Fin 3 → ℝ` with `u_i, v_j ≥ δ ∈ [0, 1/4]`,
`∑ u_i = ∑ v_j = 1`, and `u 2 ≥ v 2`. -/
theorem mat33_delta_ge {u v : Fin 3 → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4)
    (hu_ge : ∀ i, δ ≤ u i) (hv_ge : ∀ j, δ ≤ v j)
    (hu_sum : u 0 + u 1 + u 2 = 1) (hv_sum : v 0 + v 1 + v 2 = 1)
    (hu_ord : u 0 ≤ u 1 ∧ u 1 ≤ u 2) (hv_ord : v 0 ≤ v 1 ∧ v 1 ≤ v 2) (huv2 : v 2 ≤ u 2) :
    4 * δ ^ 2 ≤ 1 - (∑ i : Fin 3, u i ^ 2) - (∑ j : Fin 3, v j ^ 2) +
      ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
  let Δ : ℝ := 1 - (∑ i : Fin 3, u i ^ 2) - (∑ j : Fin 3, v j ^ 2) +
    ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2
  change 4 * δ ^ 2 ≤ Δ
  by_cases hle1 : u 2 + v 2 ≤ 1
  · have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ u 2 + δ - 3 * δ * u 2 := by
      have h0 : 0 ≤ (u 0 - δ) * (u 2 - u 0) := mul_nonneg (by linarith [hu_ge 0]) (by linarith [hu_ord.1, hu_ord.2])
      have h1 : 0 ≤ (u 1 - δ) * (u 2 - u 1) := mul_nonneg (by linarith [hu_ge 1]) (by linarith [hu_ord.2])
      have hid : (u 2 + δ - 3 * δ * u 2) - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) =
          (u 0 - δ) * (u 2 - u 0) + (u 1 - δ) * (u 2 - u 1) + (u 2 + δ) * (1 - u 0 - u 1 - u 2) := by ring
      have h0' : 1 - u 0 - u 1 - u 2 = 0 := by linarith [hu_sum]
      rw [h0', mul_zero, add_zero] at hid; linarith
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ v 2 + δ - 3 * δ * v 2 := by
      have h0 : 0 ≤ (v 0 - δ) * (v 2 - v 0) := mul_nonneg (by linarith [hv_ge 0]) (by linarith [hv_ord.1, hv_ord.2])
      have h1 : 0 ≤ (v 1 - δ) * (v 2 - v 1) := mul_nonneg (by linarith [hv_ge 1]) (by linarith [hv_ord.2])
      have hid : (v 2 + δ - 3 * δ * v 2) - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
          (v 0 - δ) * (v 2 - v 0) + (v 1 - δ) * (v 2 - v 1) + (v 2 + δ) * (1 - v 0 - v 1 - v 2) := by ring
      have h0' : 1 - v 0 - v 1 - v 2 = 0 := by linarith [hv_sum]
      rw [h0', mul_zero, add_zero] at hid; linarith
    have hpos_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu3 : ∑ i : Fin 3, u i ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := Fin.sum_univ_three _
    have hv3 : ∑ j : Fin 3, v j ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Fin.sum_univ_three _
    have hΔ_lb : 1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ Δ := by
      dsimp only [Δ]; linarith
    have hid : 1 - (u 2 + δ - 3 * δ * u 2) - (v 2 + δ - 3 * δ * v 2) =
        4 * δ ^ 2 + (1 - 3 * δ) * (1 - u 2 - v 2) + δ * (1 - 4 * δ) := by ring
    have ht1 : 0 ≤ (1 - 3 * δ) * (1 - u 2 - v 2) := mul_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ δ * (1 - 4 * δ) := mul_nonneg hδ0 (by linarith)
    linarith
  · push Not at hle1
    have hret22 : 2 * u 0 * u 1 + 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 =
        1 - (∑ i : Fin 3, u i ^ 2) - (∑ j : Fin 3, v j ^ 2) + posPart (u 2 + v 2 - 1) ^ 2 := by
      simp only [Fin.sum_univ_three, posPart, max_eq_right (by linarith : 0 ≤ u 2 + v 2 - 1)]
      have hu2 : u 2 = 1 - u 0 - u 1 := by linarith
      have hv2 : v 2 = 1 - v 0 - v 1 := by linarith
      rw [hu2, hv2]; ring
    by_cases h20 : 1 ≤ u 2 + v 0
    · have h21 : 1 ≤ u 2 + v 1 := by linarith [hv_ord.1]
      have hsum_ge : posPart (u 2 + v 2 - 1) ^ 2 + posPart (u 2 + v 1 - 1) ^ 2 + posPart (u 2 + v 0 - 1) ^ 2 ≤
          ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
        simp only [Fin.sum_univ_three]
        linarith [sq_nonneg (posPart (u 0 + v 0 - 1)), sq_nonneg (posPart (u 0 + v 1 - 1)),
          sq_nonneg (posPart (u 0 + v 2 - 1)), sq_nonneg (posPart (u 1 + v 0 - 1)),
          sq_nonneg (posPart (u 1 + v 1 - 1)), sq_nonneg (posPart (u 1 + v 2 - 1))]
      have hlb : 2 * u 0 * u 1 + (1 - u 2) ^ 2 ≤ Δ := by
        have hp21 : posPart (u 2 + v 1 - 1) = u 2 + v 1 - 1 := max_eq_right (by linarith)
        have hp20 : posPart (u 2 + v 0 - 1) = u 2 + v 0 - 1 := max_eq_right (by linarith)
        have hid : 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 + (u 2 + v 1 - 1) ^ 2 + (u 2 + v 0 - 1) ^ 2 = (1 - u 2) ^ 2 := by
          have hv2 : v 2 = 1 - v 0 - v 1 := by linarith
          rw [hv2]; ring
        dsimp only [Δ]; rw [hp21, hp20] at hsum_ge; linarith [hret22, hsum_ge, hid]
      have hu01 : 2 * δ ^ 2 ≤ 2 * u 0 * u 1 := by
        have := mul_le_mul (hu_ge 0) (hu_ge 1) hδ0 (hδ0.trans (hu_ge 0)); linarith [sq δ]
      have h1mu2 : 2 * δ ≤ 1 - u 2 := by linarith [hu_sum, hu_ge 0, hu_ge 1]
      have h1sq : 4 * δ ^ 2 ≤ (1 - u 2) ^ 2 := by
        have := mul_self_le_mul_self (by linarith) h1mu2; linarith
      linarith [hlb, hu01, h1sq, sq_nonneg δ]
    · push Not at h20
      by_cases h21 : 1 ≤ u 2 + v 1
      · have hsum_ge : posPart (u 2 + v 2 - 1) ^ 2 + posPart (u 2 + v 1 - 1) ^ 2 ≤
            ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
          simp only [Fin.sum_univ_three]
          linarith [sq_nonneg (posPart (u 0 + v 0 - 1)), sq_nonneg (posPart (u 0 + v 1 - 1)),
            sq_nonneg (posPart (u 0 + v 2 - 1)), sq_nonneg (posPart (u 1 + v 0 - 1)),
            sq_nonneg (posPart (u 1 + v 1 - 1)), sq_nonneg (posPart (u 1 + v 2 - 1)),
            sq_nonneg (posPart (u 2 + v 0 - 1))]
        have hlb : 2 * u 0 * u 1 + v 0 * ((1 - u 2) + (1 - u 2 - v 0)) ≤ Δ := by
          have hp21 : posPart (u 2 + v 1 - 1) = u 2 + v 1 - 1 := max_eq_right (by linarith)
          have hid : 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 + (u 2 + v 1 - 1) ^ 2 = v 0 * ((1 - u 2) + (1 - u 2 - v 0)) := by
            have hv2 : v 2 = 1 - v 0 - v 1 := by linarith
            rw [hv2]; ring
          dsimp only [Δ]; rw [hp21] at hsum_ge; linarith [hret22, hsum_ge, hid]
        have h1mu2 : 2 * δ ≤ 1 - u 2 := by linarith [hu_sum, hu_ge 0, hu_ge 1]
        have hu01 : 2 * δ ^ 2 ≤ 2 * u 0 * u 1 := by
          have := mul_le_mul (hu_ge 0) (hu_ge 1) hδ0 (hδ0.trans (hu_ge 0)); linarith [sq δ]
        have hv0_term : 2 * δ ^ 2 ≤ v 0 * ((1 - u 2) + (1 - u 2 - v 0)) := by
          have := mul_le_mul (hv_ge 0) (show 2 * δ ≤ (1 - u 2) + (1 - u 2 - v 0) by linarith)
            (by linarith) (hδ0.trans (hv_ge 0))
          linarith [sq δ]
        linarith [hlb, hu01, hv0_term]
      · push Not at h21
        have hsum_ge : posPart (u 2 + v 2 - 1) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
          simp only [Fin.sum_univ_three]
          linarith [sq_nonneg (posPart (u 0 + v 0 - 1)), sq_nonneg (posPart (u 0 + v 1 - 1)),
            sq_nonneg (posPart (u 0 + v 2 - 1)), sq_nonneg (posPart (u 1 + v 0 - 1)),
            sq_nonneg (posPart (u 1 + v 1 - 1)), sq_nonneg (posPart (u 1 + v 2 - 1)),
            sq_nonneg (posPart (u 2 + v 0 - 1)), sq_nonneg (posPart (u 2 + v 1 - 1))]
        set x0 := u 0 - δ
        set x1 := u 1 - δ
        set y0 := v 0 - δ
        set y1 := v 1 - δ
        set X := x0 + x1
        have hx0 : 0 ≤ x0 := by dsimp [x0]; linarith [hu_ge 0]
        have hx1 : x0 ≤ x1 := by dsimp [x0, x1]; linarith [hu_ord.1]
        have hy0 : 0 ≤ y0 := by dsimp [y0]; linarith [hv_ge 0]
        have hy1 : y0 ≤ y1 := by dsimp [y0, y1]; linarith [hv_ord.1]
        have hX_le : X ≤ y0 + y1 := by dsimp [X, x0, x1, y0, y1]; linarith [hu_sum, hv_sum, huv2]
        have hX_gt : y1 - δ < X := by dsimp [X, x0, x1, y1]; linarith [hu_sum, h21]
        have hΔ_phi : 2 * x0 * x1 + (2 * δ * X + 2 * δ * (y0 + y1) + 2 * y0 * y1 - (y0 + y1 - X) ^ 2) ≤ Δ - 4 * δ ^ 2 := by
          have hid : 2 * u 0 * u 1 + 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 - 4 * δ ^ 2 =
              2 * x0 * x1 + (2 * δ * X + 2 * δ * (y0 + y1) + 2 * y0 * y1 - (y0 + y1 - X) ^ 2) := by
            have hu2 : u 2 = 1 - 2 * δ - X := by dsimp [X, x0, x1]; linarith [hu_sum]
            have hv2 : v 2 = 1 - 2 * δ - (y0 + y1) := by dsimp [y0, y1]; linarith [hv_sum]
            have hu0' : u 0 = δ + x0 := by dsimp [x0]; ring
            have hu1' : u 1 = δ + x1 := by dsimp [x1]; ring
            have hv0' : v 0 = δ + y0 := by dsimp [y0]; ring
            have hv1' : v 1 = δ + y1 := by dsimp [y1]; ring
            rw [hu0', hu1', hv0', hv1', hu2, hv2]; dsimp only [X]; ring
          dsimp only [Δ]; linarith [hret22, hsum_ge, hid]
        by_cases hy1_le : y1 ≤ δ
        · have h1 : 0 ≤ X * (2 * δ + 2 * (y0 + y1) - X) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ y0 * (2 * δ - y0) + y1 * (2 * δ - y1) :=
            add_nonneg (mul_nonneg hy0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
          have h3 : 0 ≤ 2 * x0 * x1 := mul_nonneg (by linarith) (by linarith)
          have hid0 : (2 * δ * X + 2 * δ * (y0 + y1) + 2 * y0 * y1 - (y0 + y1 - X) ^ 2) =
              X * (2 * δ + 2 * (y0 + y1) - X) + (y0 * (2 * δ - y0) + y1 * (2 * δ - y1)) := by ring
          linarith
        · push Not at hy1_le
          have hdiff : 0 < (X - (y1 - δ)) * (2 * δ + 2 * (y0 + y1) - X - (y1 - δ)) :=
            mul_pos (by linarith) (by linarith)
          have hbase : 0 ≤ δ * (4 * y1 - 3 * δ) + y0 * (2 * y1 - y0) :=
            add_nonneg (mul_nonneg hδ0 (by linarith)) (mul_nonneg hy0 (by linarith))
          have h3 : 0 ≤ 2 * x0 * x1 := mul_nonneg (by linarith) (by linarith)
          have hid2 : (2 * δ * X + 2 * δ * (y0 + y1) + 2 * y0 * y1 - (y0 + y1 - X) ^ 2) =
              (X - (y1 - δ)) * (2 * δ + 2 * (y0 + y1) - X - (y1 - δ)) +
              (δ * (4 * y1 - 3 * δ) + y0 * (2 * y1 - y0)) := by ring
          linarith

/-- Normalized Case 2 of Lemma 8.45: `S = 2`, `3/4 ≤ M ≤ 1`, sorted `u 0 ≤ u 1 ≤ u 2`,
`v 0 ≤ v 1 ≤ v 2`, and `u 2 ≥ v 2`. -/
theorem mat33_case2_sorted (E : Fin 3 → Fin 3 → ℝ) (hE : ∀ i j, 0 ≤ E i j)
    (hS : mat33Total E = 2) {M : ℝ} (hM_ge : 3 / 4 ≤ M) (hM_le : M ≤ 1)
    (hr_le : ∀ i, mat33RowSum E i ≤ M) (hc_le : ∀ j, mat33ColSum E j ≤ M)
    (hu_ord : 1 - mat33RowSum E 0 ≤ 1 - mat33RowSum E 1 ∧ 1 - mat33RowSum E 1 ≤ 1 - mat33RowSum E 2)
    (hv_ord : 1 - mat33ColSum E 0 ≤ 1 - mat33ColSum E 1 ∧ 1 - mat33ColSum E 1 ≤ 1 - mat33ColSum E 2)
    (huv2 : 1 - mat33ColSum E 2 ≤ 1 - mat33RowSum E 2) :
    mat33W1 E ≤ 2 * M * (2 - M) ∧
    (M = 1 → mat33W1 E = 2 → mat33RowSum E 2 = 0) := by
  set δ : ℝ := 1 - M
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ14 : δ ≤ 1 / 4 := by dsimp [δ]; linarith
  let u : Fin 3 → ℝ := fun i => 1 - mat33RowSum E i
  let v : Fin 3 → ℝ := fun j => 1 - mat33ColSum E j
  have hu_ge : ∀ i, δ ≤ u i := fun i => by dsimp [u, δ]; linarith [hr_le i]
  have hv_ge : ∀ j, δ ≤ v j := fun j => by dsimp [v, δ]; linarith [hc_le j]
  have hsum_r : mat33RowSum E 0 + mat33RowSum E 1 + mat33RowSum E 2 = 2 := by
    unfold mat33Total at hS
    simp only [mat33RowSum, Fin.sum_univ_three] at hS ⊢; exact hS
  have hsum_c : mat33ColSum E 0 + mat33ColSum E 1 + mat33ColSum E 2 = 2 := by
    unfold mat33Total at hS
    rw [Finset.sum_comm] at hS
    simp only [mat33ColSum, Fin.sum_univ_three] at hS ⊢; exact hS
  have hu_sum : u 0 + u 1 + u 2 = 1 := by dsimp [u]; linarith
  have hv_sum : v 0 + v 1 + v 2 = 1 := by dsimp [v]; linarith
  let Qerr : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
    (2 * E i j ^ 2 - 2 * (1 - u i - v j) * E i j + posPart (1 - u i - v j) ^ 2 / 2)
  have hQerr_nn : 0 ≤ Qerr :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (two_sq_ge_posPart (hE i j)).1
  let Δ : ℝ := 1 - (∑ i : Fin 3, u i ^ 2) - (∑ j : Fin 3, v j ^ 2) +
    ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2
  have hW1_id : mat33W1 E + Qerr = 2 - Δ / 2 := by
    have hpos_sum : ∑ i : Fin 3, ∑ j : Fin 3, posPart (1 - u i - v j) ^ 2 =
        (∑ i : Fin 3, ∑ j : Fin 3, (1 - u i - v j) ^ 2) -
        ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
      have h1 : ∀ i j : Fin 3, posPart (1 - u i - v j) ^ 2 =
          (1 - u i - v j) ^ 2 - posPart (u i + v j - 1) ^ 2 := fun i j => by
        have hp := posPart_sq_add (u i + v j)
        have h1' : 1 - (u i + v j) = 1 - u i - v j := by ring
        rw [h1'] at hp; linarith
      simp_rw [h1, Finset.sum_sub_distrib]
    have hsq_sum : ∑ i : Fin 3, ∑ j : Fin 3, (1 - u i - v j) ^ 2 =
        3 * (∑ i : Fin 3, u i ^ 2) + 3 * (∑ j : Fin 3, v j ^ 2) - 1 := by
      simp only [Fin.sum_univ_three]
      have hu2 : u 2 = 1 - u 0 - u 1 := by linarith
      have hv2 : v 2 = 1 - v 0 - v 1 := by linarith
      rw [hu2, hv2]; ring
    have hcross : ∑ i : Fin 3, ∑ j : Fin 3, (1 - u i - v j) * E i j =
        2 - (∑ i : Fin 3, u i * (1 - u i)) - (∑ j : Fin 3, v j * (1 - v j)) := by
      have h1 : ∑ i : Fin 3, ∑ j : Fin 3, (1 - u i - v j) * E i j =
          (∑ i : Fin 3, ∑ j : Fin 3, E i j) -
          (∑ i : Fin 3, u i * ∑ j : Fin 3, E i j) -
          (∑ j : Fin 3, v j * ∑ i : Fin 3, E i j) := by
        have hterm : ∀ i j : Fin 3, (1 - u i - v j) * E i j = E i j - u i * E i j - v j * E i j :=
          fun i j => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have hS' : ∑ i : Fin 3, ∑ j : Fin 3, E i j = 2 := hS
      have hr : ∀ i : Fin 3, ∑ j : Fin 3, E i j = 1 - u i := fun i => by dsimp [u, mat33RowSum]; ring
      have hc : ∀ j : Fin 3, ∑ i : Fin 3, E i j = 1 - v j := fun j => by dsimp [v, mat33ColSum]; ring
      simp_rw [hS', hr, hc]
    have hQexp : Qerr = 2 * (∑ i : Fin 3, ∑ j : Fin 3, E i j ^ 2) -
        2 * (∑ i : Fin 3, ∑ j : Fin 3, (1 - u i - v j) * E i j) +
        (∑ i : Fin 3, ∑ j : Fin 3, posPart (1 - u i - v j) ^ 2) / 2 := by
      dsimp only [Qerr]
      have hterm : ∀ i j : Fin 3,
          2 * E i j ^ 2 - 2 * (1 - u i - v j) * E i j + posPart (1 - u i - v j) ^ 2 / 2 =
          2 * E i j ^ 2 - 2 * ((1 - u i - v j) * E i j) + posPart (1 - u i - v j) ^ 2 / 2 :=
        fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hW1_uv : mat33W1 E = (∑ i : Fin 3, (1 - u i) ^ 2) + (∑ j : Fin 3, (1 - v j) ^ 2) -
        2 * ∑ i : Fin 3, ∑ j : Fin 3, E i j ^ 2 := by
      unfold mat33W1
      have hr : ∀ i, mat33RowSum E i = 1 - u i := fun i => by dsimp [u]; ring
      have hc : ∀ j, mat33ColSum E j = 1 - v j := fun j => by dsimp [v]; ring
      simp_rw [hr, hc]
    rw [hQexp, hW1_uv, hcross, hpos_sum, hsq_sum]
    dsimp only [Δ]
    simp only [Fin.sum_univ_three]
    linarith [hu_sum, hv_sum]
  have hΔ_ge : 4 * δ ^ 2 ≤ Δ :=
    mat33_delta_ge hδ0 hδ14 hu_ge hv_ge hu_sum hv_sum hu_ord hv_ord huv2
  refine ⟨by
    have hM2 : 2 * M * (2 - M) = 2 - 2 * δ ^ 2 := by dsimp [δ]; ring
    rw [hM2]; linarith, fun hM1 hW1_eq => ?_⟩
  have hδ_eq : δ = 0 := by dsimp [δ]; linarith
  have hΔ_nn : 0 ≤ Δ := by rw [hδ_eq] at hΔ_ge; norm_num at hΔ_ge; exact hΔ_ge
  have hQerr_zero : Qerr = 0 := by linarith
  have hΔ_zero : Δ = 0 := by linarith
  have hE_eq : ∀ i j : Fin 3, E i j = posPart (1 - u i - v j) / 2 := by
    intro i j
    have hterm_zero : 2 * E i j ^ 2 - 2 * (1 - u i - v j) * E i j + posPart (1 - u i - v j) ^ 2 / 2 = 0 := by
      have hle0 : 2 * E i j ^ 2 - 2 * (1 - u i - v j) * E i j + posPart (1 - u i - v j) ^ 2 / 2 ≤ 0 := by
        calc _ ≤ ∑ j' : Fin 3, (2 * E i j' ^ 2 - 2 * (1 - u i - v j') * E i j' + posPart (1 - u i - v j') ^ 2 / 2) :=
              Finset.single_le_sum (fun j' _ => (two_sq_ge_posPart (hE i j')).1) (Finset.mem_univ j)
          _ ≤ Qerr := Finset.single_le_sum
              (f := fun i' : Fin 3 => ∑ j' : Fin 3, (2 * E i' j' ^ 2 - 2 * (1 - u i' - v j') * E i' j' + posPart (1 - u i' - v j') ^ 2 / 2))
              (fun i' _ => Finset.sum_nonneg fun j' _ => (two_sq_ge_posPart (hE i' j')).1) (Finset.mem_univ i)
          _ = 0 := hQerr_zero
      exact le_antisymm hle0 (two_sq_ge_posPart (hE i j)).1
    exact (two_sq_ge_posPart (hE i j)).2 hterm_zero
  have hpos_sum1 : ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) = 1 := by
    have h4 : ∑ i : Fin 3, ∑ j : Fin 3, posPart (1 - u i - v j) = 4 := by
      have h2E : ∑ i : Fin 3, ∑ j : Fin 3, (2 * E i j) = 4 := by
        simp_rw [← Finset.mul_sum]; change 2 * mat33Total E = 4; linarith
      rw [← h2E]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hE_eq i j]; ring
    have h3 : ∑ i : Fin 3, ∑ j : Fin 3, (1 - u i - v j) = 3 := by
      simp only [Fin.sum_univ_three]; linarith [hu_sum, hv_sum]
    have hsub : ∀ i j : Fin 3, posPart (1 - u i - v j) - posPart (u i + v j - 1) = 1 - u i - v j := fun i j => by
      have h := posPart_sub_neg (1 - u i - v j)
      rwa [show -(1 - u i - v j) = u i + v j - 1 by ring] at h
    have htot : (∑ i : Fin 3, ∑ j : Fin 3, posPart (1 - u i - v j)) -
        (∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1)) =
        ∑ i : Fin 3, ∑ j : Fin 3, (1 - u i - v j) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsub i j
    linarith
  have hu2_eq1 : u 2 = 1 := by
    by_cases hle1 : u 2 + v 2 ≤ 1
    · exfalso
      have h0 : ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          have hui : u i ≤ u 2 := by
            have hi : i = 0 ∨ i = 1 ∨ i = 2 := by obtain ⟨k, hk⟩ := i; interval_cases k <;> simp
            rcases hi with rfl | rfl | rfl <;> linarith [hu_ord.1, hu_ord.2]
          have hvj : v j ≤ v 2 := by
            have hj : j = 0 ∨ j = 1 ∨ j = 2 := by obtain ⟨k, hk⟩ := j; interval_cases k <;> simp
            rcases hj with rfl | rfl | rfl <;> linarith [hv_ord.1, hv_ord.2]
          exact max_eq_left (by linarith)
      linarith
    · push Not at hle1
      have hret22 : 2 * u 0 * u 1 + 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 =
          1 - (∑ i : Fin 3, u i ^ 2) - (∑ j : Fin 3, v j ^ 2) + posPart (u 2 + v 2 - 1) ^ 2 := by
        simp only [Fin.sum_univ_three, posPart, max_eq_right (by linarith : 0 ≤ u 2 + v 2 - 1)]
        have hu2 : u 2 = 1 - u 0 - u 1 := by linarith
        have hv2 : v 2 = 1 - v 0 - v 1 := by linarith
        rw [hu2, hv2]; ring
      by_cases h20 : 1 ≤ u 2 + v 0
      · have h21 : 1 ≤ u 2 + v 1 := by linarith [hv_ord.1]
        have hsum_ge : posPart (u 2 + v 2 - 1) ^ 2 + posPart (u 2 + v 1 - 1) ^ 2 + posPart (u 2 + v 0 - 1) ^ 2 ≤
            ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
          simp only [Fin.sum_univ_three]
          linarith [sq_nonneg (posPart (u 0 + v 0 - 1)), sq_nonneg (posPart (u 0 + v 1 - 1)),
            sq_nonneg (posPart (u 0 + v 2 - 1)), sq_nonneg (posPart (u 1 + v 0 - 1)),
            sq_nonneg (posPart (u 1 + v 1 - 1)), sq_nonneg (posPart (u 1 + v 2 - 1))]
        have hlb : 2 * u 0 * u 1 + (1 - u 2) ^ 2 ≤ Δ := by
          have hp21 : posPart (u 2 + v 1 - 1) = u 2 + v 1 - 1 := max_eq_right (by linarith)
          have hp20 : posPart (u 2 + v 0 - 1) = u 2 + v 0 - 1 := max_eq_right (by linarith)
          have hid : 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 + (u 2 + v 1 - 1) ^ 2 + (u 2 + v 0 - 1) ^ 2 = (1 - u 2) ^ 2 := by
            have hv2 : v 2 = 1 - v 0 - v 1 := by linarith
            rw [hv2]; ring
          dsimp only [Δ]; rw [hp21, hp20] at hsum_ge; linarith [hret22, hsum_ge, hid]
        have hu0 : 0 ≤ u 0 := by linarith [hu_ge 0]
        have hu1 : 0 ≤ u 1 := by linarith [hu_ge 1]
        have h2u01 : 0 ≤ 2 * u 0 * u 1 := mul_nonneg (by linarith) hu1
        have hsq0 : (1 - u 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)]
      · push Not at h20
        by_cases h21 : 1 ≤ u 2 + v 1
        · exfalso
          have hsum_ge : posPart (u 2 + v 2 - 1) ^ 2 + posPart (u 2 + v 1 - 1) ^ 2 ≤
              ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
            simp only [Fin.sum_univ_three]
            linarith [sq_nonneg (posPart (u 0 + v 0 - 1)), sq_nonneg (posPart (u 0 + v 1 - 1)),
              sq_nonneg (posPart (u 0 + v 2 - 1)), sq_nonneg (posPart (u 1 + v 0 - 1)),
              sq_nonneg (posPart (u 1 + v 1 - 1)), sq_nonneg (posPart (u 1 + v 2 - 1)),
              sq_nonneg (posPart (u 2 + v 0 - 1))]
          have hlb : 2 * u 0 * u 1 + v 0 * ((1 - u 2) + (1 - u 2 - v 0)) ≤ Δ := by
            have hp21 : posPart (u 2 + v 1 - 1) = u 2 + v 1 - 1 := max_eq_right (by linarith)
            have hid : 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 + (u 2 + v 1 - 1) ^ 2 = v 0 * ((1 - u 2) + (1 - u 2 - v 0)) := by
              have hv2 : v 2 = 1 - v 0 - v 1 := by linarith
              rw [hv2]; ring
            dsimp only [Δ]; rw [hp21] at hsum_ge; linarith [hret22, hsum_ge, hid]
          have hu0_nn : 0 ≤ u 0 := by linarith [hu_ge 0]
          have hu1_nn : 0 ≤ u 1 := by linarith [hu_ge 1]
          have hv0_nn : 0 ≤ v 0 := by linarith [hv_ge 0]
          have hv1_nn : 0 ≤ v 1 := by linarith [hv_ge 1]
          have h2u01_nn : 0 ≤ 2 * u 0 * u 1 := mul_nonneg (by linarith) hu1_nn
          have hpos_fac : 0 < (1 - u 2) + (1 - u 2 - v 0) := by linarith [hu_sum]
          have hv0_eq0 : v 0 = 0 := by
            have hmul0 : v 0 * ((1 - u 2) + (1 - u 2 - v 0)) = 0 :=
              le_antisymm (by linarith) (mul_nonneg hv0_nn (le_of_lt hpos_fac))
            exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hpos_fac)
          have hu0_eq0 : u 0 = 0 := by
            have h0 : u 0 * u 1 = 0 := by rw [hv0_eq0, zero_mul, add_zero] at hlb; linarith [mul_nonneg hu0_nn hu1_nn]
            rcases mul_eq_zero.mp h0 with h | h
            · exact h
            · linarith [hu_ord.1]
          have hu1_eq : u 1 = 1 - u 2 := by linarith [hu_sum]
          have hv1_eq : v 1 = 1 - v 2 := by linarith [hv_sum]
          -- Evaluate all 9 `posPart (u i + v j - 1)` explicitly:
          have h9 : ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) = 2 * u 2 - 1 := by
            simp only [Fin.sum_univ_three, posPart, hu0_eq0, hv0_eq0, hu1_eq, hv1_eq]
            rw [max_eq_left (by linarith : (0 : ℝ) + 0 - 1 ≤ 0),
                max_eq_left (by linarith : (0 : ℝ) + (1 - v 2) - 1 ≤ 0),
                max_eq_left (by linarith : (0 : ℝ) + v 2 - 1 ≤ 0),
                max_eq_left (by linarith : (1 - u 2) + 0 - 1 ≤ 0),
                max_eq_left (by linarith : (1 - u 2) + (1 - v 2) - 1 ≤ 0),
                max_eq_left (by linarith : (1 - u 2) + v 2 - 1 ≤ 0),
                max_eq_left (by linarith : u 2 + 0 - 1 ≤ 0),
                max_eq_right (by linarith : (0 : ℝ) ≤ u 2 + (1 - v 2) - 1),
                max_eq_right (by linarith : (0 : ℝ) ≤ u 2 + v 2 - 1)]
            ring
          linarith
        · -- `u 2 + v 1 < 1`: `v 1 > 0` gives strictly positive `Δ > 0`, contradiction!
          exfalso
          push Not at h21
          have hv0_nn : 0 ≤ v 0 := by linarith [hv_ge 0]
          have hv1_nn : 0 ≤ v 1 := by linarith [hv_ge 1]
          have hu0_nn : 0 ≤ u 0 := by linarith [hu_ge 0]
          have hu1_nn : 0 ≤ u 1 := by linarith [hu_ge 1]
          have hv1_pos : 0 < v 1 := by
            by_contra hle0
            have hv10 : v 1 = 0 := le_antisymm (le_of_not_gt hle0) hv1_nn
            have hv00 : v 0 = 0 := le_antisymm (hv10 ▸ hv_ord.1) hv0_nn
            have hv21 : v 2 = 1 := by linarith [hv_sum]
            have hu21 : u 2 = 1 := le_antisymm (by linarith [hu_sum]) (by linarith [huv2])
            linarith
          have hsum_ge : posPart (u 2 + v 2 - 1) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, posPart (u i + v j - 1) ^ 2 := by
            simp only [Fin.sum_univ_three]
            linarith [sq_nonneg (posPart (u 0 + v 0 - 1)), sq_nonneg (posPart (u 0 + v 1 - 1)),
              sq_nonneg (posPart (u 0 + v 2 - 1)), sq_nonneg (posPart (u 1 + v 0 - 1)),
              sq_nonneg (posPart (u 1 + v 1 - 1)), sq_nonneg (posPart (u 1 + v 2 - 1)),
              sq_nonneg (posPart (u 2 + v 0 - 1)), sq_nonneg (posPart (u 2 + v 1 - 1))]
          set X := u 0 + u 1
          have hX_le : X ≤ v 0 + v 1 := by dsimp [X]; linarith [hu_sum, hv_sum, huv2]
          have hX_gt : v 1 < X := by dsimp [X]; linarith [hu_sum, h21]
          have hdiff : 0 < (X - v 1) * (2 * (v 0 + v 1) - X - v 1) := mul_pos (by linarith) (by linarith)
          have hbase : 0 ≤ v 0 * (2 * v 1 - v 0) := mul_nonneg hv0_nn (by linarith [hv_ord.1])
          have h2u01 : 0 ≤ 2 * u 0 * u 1 := mul_nonneg (by linarith) hu1_nn
          have hid : 2 * u 0 * u 1 + 2 * v 0 * v 1 - (u 2 - v 2) ^ 2 =
              2 * u 0 * u 1 + (X - v 1) * (2 * (v 0 + v 1) - X - v 1) + v 0 * (2 * v 1 - v 0) := by
            have hu2 : u 2 = 1 - X := by dsimp [X]; linarith [hu_sum]
            have hv2 : v 2 = 1 - (v 0 + v 1) := by linarith [hv_sum]
            rw [hu2, hv2]; dsimp only [X]; ring
          dsimp only [Δ] at hΔ_zero
          linarith [hret22, hsum_ge, hid]
  dsimp only [u] at hu2_eq1; linarith

/-- **Lemma 8.45 (`Lemma_Ks_Mat33`)**. -/
theorem _root_.CapsetPaper.PartII.lemma_ks_mat33 : Lemma_Ks_Mat33 := by
  intro E hE S M hS_pos hM_le
  have hS_eq : mat33Total E = S := rfl
  have hr_le : ∀ i : Fin 3, mat33RowSum E i ≤ M := fun i => by
    dsimp only [M, mat33MaxLine]
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hc_le : ∀ j : Fin 3, mat33ColSum E j ≤ M := fun j => by
    dsimp only [M, mat33MaxLine]
    fin_cases j
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hsum_r : mat33RowSum E 0 + mat33RowSum E 1 + mat33RowSum E 2 = S := by
    dsimp only [S, mat33Total, mat33RowSum]; simp only [Fin.sum_univ_three]
  have hsum_c : mat33ColSum E 0 + mat33ColSum E 1 + mat33ColSum E 2 = S := by
    dsimp only [S, mat33Total, mat33ColSum]; rw [Finset.sum_comm]; simp only [Fin.sum_univ_three]
  have hM_ge_S3 : S / 3 ≤ M := by linarith [hr_le 0, hr_le 1, hr_le 2]
  by_cases hcase1 : M ≤ 4 * S / 9
  · -- Case 1: `S / 3 ≤ M ≤ 4 S / 9`
    have hproj : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (E i j - ((mat33RowSum E i + mat33ColSum E j) / 3 - S / 9)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hproj_id : ∑ i : Fin 3, ∑ j : Fin 3, (E i j - ((mat33RowSum E i + mat33ColSum E j) / 3 - S / 9)) ^ 2 =
        (∑ i : Fin 3, ∑ j : Fin 3, E i j ^ 2) -
        (∑ i : Fin 3, mat33RowSum E i ^ 2) / 3 -
        (∑ j : Fin 3, mat33ColSum E j ^ 2) / 3 + S ^ 2 / 9 := by
      simp only [Fin.sum_univ_three, mat33RowSum, mat33ColSum] at hsum_r ⊢
      have hS' : (E 0 0 + E 0 1 + E 0 2) + (E 1 0 + E 1 1 + E 1 2) + (E 2 0 + E 2 1 + E 2 2) = S := hsum_r
      rw [← hS']; ring
    have hW1_proj : mat33W1 E ≤ (∑ i : Fin 3, mat33RowSum E i ^ 2) / 3 +
        (∑ j : Fin 3, mat33ColSum E j ^ 2) / 3 + 2 * S ^ 2 / 9 := by
      unfold mat33W1; linarith
    have hr_sq : ∑ i : Fin 3, mat33RowSum E i ^ 2 ≤ 2 * M ^ 2 + (S - 2 * M) ^ 2 := by
      rw [Fin.sum_univ_three, ← hsum_r]; exact sum_sq_three_le (hr_le 0) (hr_le 1) (hr_le 2)
    have hc_sq : ∑ j : Fin 3, mat33ColSum E j ^ 2 ≤ 2 * M ^ 2 + (S - 2 * M) ^ 2 := by
      rw [Fin.sum_univ_three, ← hsum_c]; exact sum_sq_three_le (hc_le 0) (hc_le 1) (hc_le 2)
    have hquad_id : (2 * M ^ 2 + (S - 2 * M) ^ 2) / 3 + (2 * M ^ 2 + (S - 2 * M) ^ 2) / 3 + 2 * S ^ 2 / 9 =
        2 * M * (S - M) - 2 / 9 * (3 * M - S) * (4 * S - 9 * M) := by ring
    exact ⟨by nlinarith, fun hMeq => by linarith⟩
  · -- Case 2: `4 S / 9 < M ≤ S / 2` (so `3 S / 8 ≤ M ≤ S / 2`), rescale by `2 / S` and sort!
    push Not at hcase1
    let c : ℝ := 2 / S
    have hc_pos : 0 < c := div_pos (by norm_num) hS_pos
    let F : Fin 3 → Fin 3 → ℝ := fun i j => c * E i j
    have hF_nn : ∀ i j, 0 ≤ F i j := fun i j => mul_nonneg (le_of_lt hc_pos) (hE i j)
    have hF_row : ∀ i, mat33RowSum F i = c * mat33RowSum E i := fun i => by
      dsimp [F, mat33RowSum]; rw [← Finset.mul_sum]
    have hF_col : ∀ j, mat33ColSum F j = c * mat33ColSum E j := fun j => by
      dsimp [F, mat33ColSum]; rw [← Finset.mul_sum]
    have hF_tot : mat33Total F = 2 := by
      have : mat33Total F = c * S := by
        dsimp [F, S, mat33Total]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [this]; dsimp [c]; field_simp [ne_of_gt hS_pos]
    have hF_W1 : mat33W1 F = c ^ 2 * mat33W1 E := by
      unfold mat33W1
      simp only [hF_row, hF_col, F, mul_pow, ← Finset.mul_sum]
      ring
    let M' := c * M
    have hM'_ge : 3 / 4 ≤ M' := by
      dsimp [M', c]; rw [div_mul_eq_mul_div, le_div_iff₀ hS_pos]; linarith
    have hM'_le : M' ≤ 1 := by
      dsimp [M', c]; rw [div_mul_eq_mul_div, div_le_iff₀ hS_pos]; linarith
    have hF_rle : ∀ i, mat33RowSum F i ≤ M' := fun i => by rw [hF_row]; exact mul_le_mul_of_nonneg_left (hr_le i) (le_of_lt hc_pos)
    have hF_cle : ∀ j, mat33ColSum F j ≤ M' := fun j => by rw [hF_col]; exact mul_le_mul_of_nonneg_left (hc_le j) (le_of_lt hc_pos)
    obtain ⟨σ, hσ⟩ := exists_sort_perm3 (fun i => 1 - mat33RowSum F i)
    obtain ⟨τ, hτ⟩ := exists_sort_perm3 (fun j => 1 - mat33ColSum F j)
    -- Apply `mat33_case2_sorted` to either `(i, j) ↦ F (σ i) (τ j)` or its transpose!
    have hperm_props : ∀ (G : Fin 3 → Fin 3 → ℝ) (p q : Equiv.Perm (Fin 3)),
        (∀ i j, 0 ≤ G i j) → mat33Total G = 2 →
        (∀ i, mat33RowSum G i ≤ M') → (∀ j, mat33ColSum G j ≤ M') →
        let H : Fin 3 → Fin 3 → ℝ := fun i j => G (p i) (q j)
        (∀ i j, 0 ≤ H i j) ∧ mat33Total H = 2 ∧ mat33W1 H = mat33W1 G ∧
        (∀ i, mat33RowSum H i = mat33RowSum G (p i)) ∧
        (∀ j, mat33ColSum H j = mat33ColSum G (q j)) := by
      intro G p q hG hGt _ _ H
      have hHr : ∀ i, mat33RowSum H i = mat33RowSum G (p i) := fun i => Equiv.sum_comp q (fun j => G (p i) j)
      have hHc : ∀ j, mat33ColSum H j = mat33ColSum G (q j) := fun j => Equiv.sum_comp p (fun i => G i (q j))
      have hHtot : mat33Total H = 2 := by
        rw [← hGt]; dsimp only [mat33Total]
        calc ∑ i : Fin 3, ∑ j : Fin 3, H i j = ∑ i : Fin 3, mat33RowSum H i := rfl
          _ = ∑ i : Fin 3, mat33RowSum G (p i) := Finset.sum_congr rfl fun i _ => hHr i
          _ = ∑ i : Fin 3, mat33RowSum G i := Equiv.sum_comp p (mat33RowSum G)
          _ = ∑ i : Fin 3, ∑ j : Fin 3, G i j := rfl
      have hHW1 : mat33W1 H = mat33W1 G := by
        unfold mat33W1
        have hs1 : ∑ i : Fin 3, mat33RowSum H i ^ 2 = ∑ i : Fin 3, mat33RowSum G i ^ 2 := by
          simp_rw [hHr]; exact Equiv.sum_comp p (fun i => mat33RowSum G i ^ 2)
        have hs2 : ∑ j : Fin 3, mat33ColSum H j ^ 2 = ∑ j : Fin 3, mat33ColSum G j ^ 2 := by
          simp_rw [hHc]; exact Equiv.sum_comp q (fun j => mat33ColSum G j ^ 2)
        have hs3 : ∑ i : Fin 3, ∑ j : Fin 3, H i j ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, G i j ^ 2 := by
          have hin : ∀ i : Fin 3, ∑ j : Fin 3, H i j ^ 2 = ∑ j : Fin 3, G (p i) j ^ 2 := fun i =>
            Equiv.sum_comp q (fun j => G (p i) j ^ 2)
          simp_rw [hin]; exact Equiv.sum_comp p (fun i => ∑ j : Fin 3, G i j ^ 2)
        rw [hs1, hs2, hs3]
      exact ⟨fun i j => hG (p i) (q j), hHtot, hHW1, hHr, hHc⟩
    obtain ⟨hH_nn, hH_tot, hH_W1, hH_r, hH_c⟩ := hperm_props F σ τ hF_nn hF_tot hF_rle hF_cle
    let H : Fin 3 → Fin 3 → ℝ := fun i j => F (σ i) (τ j)
    have hW1_back : mat33W1 H ≤ 2 * M' * (2 - M') → mat33W1 E ≤ 2 * M * (S - M) := fun h => by
      rw [hH_W1, hF_W1] at h
      have hscale : 2 * M' * (2 - M') = c ^ 2 * (2 * M * (S - M)) := by
        dsimp [M', c]; field_simp [ne_of_gt hS_pos]
      rw [hscale] at h
      exact le_of_mul_le_mul_left h (sq_pos_of_pos hc_pos)
    by_cases huv : 1 - mat33ColSum H 2 ≤ 1 - mat33RowSum H 2
    · obtain ⟨hub, heq⟩ := mat33_case2_sorted H hH_nn hH_tot hM'_ge hM'_le
        (fun i => hH_r i ▸ hF_rle (σ i)) (fun j => hH_c j ▸ hF_cle (τ j))
        (by rw [hH_r, hH_r, hH_r]; exact hσ) (by rw [hH_c, hH_c, hH_c]; exact hτ) huv
      refine ⟨hW1_back hub, fun hM_half hW1_eq => ?_⟩
      left; refine ⟨σ 2, ?_⟩
      have hM'1 : M' = 1 := by dsimp [M', c]; rw [hM_half]; field_simp [ne_of_gt hS_pos]
      have hHW2 : mat33W1 H = 2 := by
        rw [hH_W1, hF_W1, hW1_eq]; dsimp [c]; field_simp [ne_of_gt hS_pos]
      have h0 := heq hM'1 hHW2
      rw [hH_r 2, hF_row] at h0
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc_pos)
    · push Not at huv
      let Ht : Fin 3 → Fin 3 → ℝ := fun i j => H j i
      have hHt_r : ∀ i, mat33RowSum Ht i = mat33ColSum H i := fun _ => rfl
      have hHt_c : ∀ j, mat33ColSum Ht j = mat33RowSum H j := fun _ => rfl
      have hHt_tot : mat33Total Ht = 2 := by
        unfold mat33Total Ht; rw [Finset.sum_comm]; exact hH_tot
      have hHt_W1 : mat33W1 Ht = mat33W1 H := by
        unfold mat33W1; rw [show ∑ i : Fin 3, ∑ j : Fin 3, Ht i j ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, H i j ^ 2 from Finset.sum_comm]
        simp only [hHt_r, hHt_c]; ring
      obtain ⟨hub, heq⟩ := mat33_case2_sorted Ht (fun i j => hH_nn j i) hHt_tot hM'_ge hM'_le
        (fun i => hHt_r i ▸ hH_c i ▸ hF_cle (τ i)) (fun j => hHt_c j ▸ hH_r j ▸ hF_rle (σ j))
        (by rw [hHt_r, hHt_r, hHt_r, hH_c, hH_c, hH_c]; exact hτ)
        (by rw [hHt_c, hHt_c, hHt_c, hH_r, hH_r, hH_r]; exact hσ) (le_of_lt huv)
      refine ⟨hW1_back (hHt_W1 ▸ hub), fun hM_half hW1_eq => ?_⟩
      right; refine ⟨τ 2, ?_⟩
      have hM'1 : M' = 1 := by dsimp [M', c]; rw [hM_half]; field_simp [ne_of_gt hS_pos]
      have hHW2 : mat33W1 Ht = 2 := by
        rw [hHt_W1, hH_W1, hF_W1, hW1_eq]; dsimp [c]; field_simp [ne_of_gt hS_pos]
      have h0 := heq hM'1 hHW2
      rw [hHt_r 2, hH_c 2, hF_col] at h0
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc_pos)

/-! ## Lemma 8.46: Balanced six-point Ptolemaic inequality -/

/-- **Lemma 8.46 (`Lemma_Ks_SixPtPtolemy`)**. -/
theorem _root_.CapsetPaper.PartII.lemma_ks_sixPtPtolemy : Lemma_Ks_SixPtPtolemy := by
  intro d hd hpt S_AA S_BB S_AB
  let D : Fin 3 → Fin 3 → ℝ := fun i k => d (Sum.inl i) (Sum.inr k)
  have hD_nn : ∀ i k, 0 ≤ D i k := fun i k => hd.nonneg _ _
  have hSAA_nn : 0 ≤ S_AA := add_nonneg (add_nonneg (hd.nonneg _ _) (hd.nonneg _ _)) (hd.nonneg _ _)
  have hSBB_nn : 0 ≤ S_BB := add_nonneg (add_nonneg (hd.nonneg _ _) (hd.nonneg _ _)) (hd.nonneg _ _)
  have hSAB_nn : 0 ≤ S_AB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hd.nonneg _ _
  have hSAB_exp : S_AB = D 0 0 + D 0 1 + D 0 2 + D 1 0 + D 1 1 + D 1 2 + D 2 0 + D 2 1 + D 2 2 := by
    dsimp only [S_AB, D]; simp only [Fin.sum_univ_three]; ring
  by_cases hS0 : S_AB = 0
  · have hD0 : ∀ i k, D i k = 0 := fun i k => by
      have hle : D i k ≤ S_AB := by
        dsimp only [S_AB, D]
        calc _ ≤ ∑ k' : Fin 3, d (Sum.inl i) (Sum.inr k') :=
              Finset.single_le_sum (fun _ _ => hd.nonneg _ _) (Finset.mem_univ k)
          _ ≤ ∑ i' : Fin 3, ∑ k' : Fin 3, d (Sum.inl i') (Sum.inr k') :=
              Finset.single_le_sum (f := fun i' : Fin 3 => ∑ k' : Fin 3, d (Sum.inl i') (Sum.inr k'))
                (fun _ _ => Finset.sum_nonneg fun _ _ => hd.nonneg _ _) (Finset.mem_univ i)
      exact le_antisymm (hS0 ▸ hle) (hD_nn i k)
    have hAA0 : S_AA = 0 := by
      have h01 : d (Sum.inl 0) (Sum.inl 1) ≤ D 0 0 + D 1 0 := by
        simpa [D, hd.symm (Sum.inr 0) (Sum.inl 1)] using hd.triangle (Sum.inl 0) (Sum.inr 0) (Sum.inl 1)
      have h02 : d (Sum.inl 0) (Sum.inl 2) ≤ D 0 0 + D 2 0 := by
        simpa [D, hd.symm (Sum.inr 0) (Sum.inl 2)] using hd.triangle (Sum.inl 0) (Sum.inr 0) (Sum.inl 2)
      have h12 : d (Sum.inl 1) (Sum.inl 2) ≤ D 1 0 + D 2 0 := by
        simpa [D, hd.symm (Sum.inr 0) (Sum.inl 2)] using hd.triangle (Sum.inl 1) (Sum.inr 0) (Sum.inl 2)
      have hle : S_AA ≤ 0 := by dsimp [S_AA]; linarith [hD0 0 0, hD0 1 0, hD0 2 0]
      exact le_antisymm hle hSAA_nn
    have hBB0 : S_BB = 0 := by
      have h01 : d (Sum.inr 0) (Sum.inr 1) ≤ D 0 0 + D 0 1 := by
        simpa [D, hd.symm (Sum.inr 0) (Sum.inl 0)] using hd.triangle (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)
      have h02 : d (Sum.inr 0) (Sum.inr 2) ≤ D 0 0 + D 0 2 := by
        simpa [D, hd.symm (Sum.inr 0) (Sum.inl 0)] using hd.triangle (Sum.inr 0) (Sum.inl 0) (Sum.inr 2)
      have h12 : d (Sum.inr 1) (Sum.inr 2) ≤ D 0 1 + D 0 2 := by
        simpa [D, hd.symm (Sum.inr 1) (Sum.inl 0)] using hd.triangle (Sum.inr 1) (Sum.inl 0) (Sum.inr 2)
      have hle : S_BB ≤ 0 := by dsimp [S_BB]; linarith [hD0 0 0, hD0 0 1, hD0 0 2]
      exact le_antisymm hle hSBB_nn
    exact ⟨by linarith, fun _ _ => ⟨1, fun i => hD0 i i⟩⟩
  have hS_pos : 0 < S_AB := lt_of_le_of_ne hSAB_nn (Ne.symm hS0)
  -- Build the `3 × 3` matrix `E` whose row sums are even-perm sums and col sums are odd-perm sums!
  let E : Fin 3 → Fin 3 → ℝ :=
    ![![D 0 0, D 1 1, D 2 2], ![D 1 2, D 2 0, D 0 1], ![D 2 1, D 0 2, D 1 0]]
  have hE_nn : ∀ i j, 0 ≤ E i j := fun i j => by fin_cases i <;> fin_cases j <;> exact hD_nn _ _
  have hE_tot : mat33Total E = S_AB := by
    dsimp only [mat33Total, E]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith [hSAB_exp]
  -- Explicit row sums (`r0, r1, r2`) and column sums (`c0, c1, c2`) = the 6 permutation sums `P_π`
  have hr0 : mat33RowSum E 0 = D 0 0 + D 1 1 + D 2 2 := by simp [mat33RowSum, E, Fin.sum_univ_three]
  have hr1 : mat33RowSum E 1 = D 1 2 + D 2 0 + D 0 1 := by simp [mat33RowSum, E, Fin.sum_univ_three]
  have hr2 : mat33RowSum E 2 = D 2 1 + D 0 2 + D 1 0 := by simp [mat33RowSum, E, Fin.sum_univ_three]
  have hc0 : mat33ColSum E 0 = D 0 0 + D 1 2 + D 2 1 := by simp [mat33ColSum, E, Fin.sum_univ_three]
  have hc1 : mat33ColSum E 1 = D 1 1 + D 2 0 + D 0 2 := by simp [mat33ColSum, E, Fin.sum_univ_three]
  have hc2 : mat33ColSum E 2 = D 2 2 + D 0 1 + D 1 0 := by simp [mat33ColSum, E, Fin.sum_univ_three]
  -- Triangle inequality bound `S_AA ≤ S_AB - P_π` and `S_BB ≤ S_AB - P_π` for all 6 permutations `π`
  have htri_A : ∀ i j k : Fin 3, d (Sum.inl i) (Sum.inl j) ≤ D i k + D j k := fun i j k => by
    have h := hd.triangle (Sum.inl i) (Sum.inr k) (Sum.inl j)
    rw [hd.symm (Sum.inr k) (Sum.inl j)] at h; exact h
  have htri_B : ∀ i j k : Fin 3, d (Sum.inr i) (Sum.inr j) ≤ D k i + D k j := fun i j k => by
    have h := hd.triangle (Sum.inr i) (Sum.inl k) (Sum.inr j)
    rw [hd.symm (Sum.inr i) (Sum.inl k)] at h; exact h
  let M := mat33MaxLine E
  have hSAA_le : S_AA ≤ S_AB - M := by
    have h_r0 : S_AA ≤ S_AB - mat33RowSum E 0 := by
      dsimp only [S_AA]; linarith [htri_A 0 1 2, htri_A 0 2 1, htri_A 1 2 0, hr0, hSAB_exp]
    have h_r1 : S_AA ≤ S_AB - mat33RowSum E 1 := by
      dsimp only [S_AA]; linarith [htri_A 0 1 0, htri_A 0 2 2, htri_A 1 2 1, hr1, hSAB_exp]
    have h_r2 : S_AA ≤ S_AB - mat33RowSum E 2 := by
      dsimp only [S_AA]; linarith [htri_A 0 1 1, htri_A 0 2 0, htri_A 1 2 2, hr2, hSAB_exp]
    have h_c0 : S_AA ≤ S_AB - mat33ColSum E 0 := by
      dsimp only [S_AA]; linarith [htri_A 0 1 1, htri_A 0 2 2, htri_A 1 2 0, hc0, hSAB_exp]
    have h_c1 : S_AA ≤ S_AB - mat33ColSum E 1 := by
      dsimp only [S_AA]; linarith [htri_A 0 1 0, htri_A 0 2 1, htri_A 1 2 2, hc1, hSAB_exp]
    have h_c2 : S_AA ≤ S_AB - mat33ColSum E 2 := by
      dsimp only [S_AA]; linarith [htri_A 0 1 2, htri_A 0 2 0, htri_A 1 2 1, hc2, hSAB_exp]
    dsimp only [M, mat33MaxLine]
    have : max (max (mat33RowSum E 0) (max (mat33RowSum E 1) (mat33RowSum E 2)))
               (max (mat33ColSum E 0) (max (mat33ColSum E 1) (mat33ColSum E 2))) ≤ S_AB - S_AA :=
      max_le (max_le (by linarith) (max_le (by linarith) (by linarith)))
             (max_le (by linarith) (max_le (by linarith) (by linarith)))
    linarith
  have hSBB_le : S_BB ≤ S_AB - M := by
    have h_r0 : S_BB ≤ S_AB - mat33RowSum E 0 := by
      dsimp only [S_BB]; linarith [htri_B 0 1 2, htri_B 0 2 1, htri_B 1 2 0, hr0, hSAB_exp]
    have h_r1 : S_BB ≤ S_AB - mat33RowSum E 1 := by
      dsimp only [S_BB]; linarith [htri_B 0 1 1, htri_B 0 2 0, htri_B 1 2 2, hr1, hSAB_exp]
    have h_r2 : S_BB ≤ S_AB - mat33RowSum E 2 := by
      dsimp only [S_BB]; linarith [htri_B 0 1 0, htri_B 0 2 2, htri_B 1 2 1, hr2, hSAB_exp]
    have h_c0 : S_BB ≤ S_AB - mat33ColSum E 0 := by
      dsimp only [S_BB]; linarith [htri_B 0 1 1, htri_B 0 2 2, htri_B 1 2 0, hc0, hSAB_exp]
    have h_c1 : S_BB ≤ S_AB - mat33ColSum E 1 := by
      dsimp only [S_BB]; linarith [htri_B 0 1 0, htri_B 0 2 1, htri_B 1 2 2, hc1, hSAB_exp]
    have h_c2 : S_BB ≤ S_AB - mat33ColSum E 2 := by
      dsimp only [S_BB]; linarith [htri_B 0 1 2, htri_B 0 2 0, htri_B 1 2 1, hc2, hSAB_exp]
    dsimp only [M, mat33MaxLine]
    have : max (max (mat33RowSum E 0) (max (mat33RowSum E 1) (mat33RowSum E 2)))
               (max (mat33ColSum E 0) (max (mat33ColSum E 1) (mat33ColSum E 2))) ≤ S_AB - S_BB :=
      max_le (max_le (by linarith) (max_le (by linarith) (by linarith)))
             (max_le (by linarith) (max_le (by linarith) (by linarith)))
    linarith
  by_cases hM_gt : S_AB / 2 < M
  · exact ⟨by linarith, fun h1 _ => by linarith⟩
  push Not at hM_gt
  -- Sum Ptolemy's inequality over all 9 quadruples `{a_i, a_j, b_k, b_l}`: `2 * S_AA * S_BB ≤ mat33W1 E`!
  have hptol_pair : ∀ i j k l : Fin 3,
      d (Sum.inl i) (Sum.inl j) * d (Sum.inr k) (Sum.inr l) ≤ D i k * D j l + D i l * D j k := fun i j k l => by
    have h := hpt (Sum.inl i) (Sum.inl j) (Sum.inr k) (Sum.inr l)
    rw [hd.symm (Sum.inl j) (Sum.inr l), hd.symm (Sum.inl j) (Sum.inr k)] at h
    simpa only [D, hd.symm] using h
  have hW1_id : mat33W1 E = 2 *
      ((D 0 0 * D 1 1 + D 0 1 * D 1 0) + (D 0 0 * D 1 2 + D 0 2 * D 1 0) + (D 0 1 * D 1 2 + D 0 2 * D 1 1) +
       (D 0 0 * D 2 1 + D 0 1 * D 2 0) + (D 0 0 * D 2 2 + D 0 2 * D 2 0) + (D 0 1 * D 2 2 + D 0 2 * D 2 1) +
       (D 1 0 * D 2 1 + D 1 1 * D 2 0) + (D 1 0 * D 2 2 + D 1 2 * D 2 0) + (D 1 1 * D 2 2 + D 1 2 * D 2 1)) := by
    unfold mat33W1
    simp only [Fin.sum_univ_three, hr0, hr1, hr2, hc0, hc1, hc2, E,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hprod_le : 2 * (S_AA * S_BB) ≤ mat33W1 E := by
    have hexp : S_AA * S_BB =
        d (Sum.inl 0) (Sum.inl 1) * d (Sum.inr 0) (Sum.inr 1) +
        d (Sum.inl 0) (Sum.inl 1) * d (Sum.inr 0) (Sum.inr 2) +
        d (Sum.inl 0) (Sum.inl 1) * d (Sum.inr 1) (Sum.inr 2) +
        d (Sum.inl 0) (Sum.inl 2) * d (Sum.inr 0) (Sum.inr 1) +
        d (Sum.inl 0) (Sum.inl 2) * d (Sum.inr 0) (Sum.inr 2) +
        d (Sum.inl 0) (Sum.inl 2) * d (Sum.inr 1) (Sum.inr 2) +
        d (Sum.inl 1) (Sum.inl 2) * d (Sum.inr 0) (Sum.inr 1) +
        d (Sum.inl 1) (Sum.inl 2) * d (Sum.inr 0) (Sum.inr 2) +
        d (Sum.inl 1) (Sum.inl 2) * d (Sum.inr 1) (Sum.inr 2) := by
      dsimp only [S_AA, S_BB]; ring
    rw [hW1_id, hexp]
    linarith [hptol_pair 0 1 0 1, hptol_pair 0 1 0 2, hptol_pair 0 1 1 2,
              hptol_pair 0 2 0 1, hptol_pair 0 2 0 2, hptol_pair 0 2 1 2,
              hptol_pair 1 2 0 1, hptol_pair 1 2 0 2, hptol_pair 1 2 1 2]
  obtain ⟨hmat_ub, hmat_eq⟩ := lemma_ks_mat33 E hE_nn (hE_tot ▸ hS_pos) (hE_tot ▸ hM_gt)
  rw [hE_tot] at hmat_ub hmat_eq
  have hprod_M : S_AA * S_BB ≤ M * (S_AB - M) := by linarith
  have hsum_le : S_AA + S_BB ≤ S_AB := by
    by_cases hA_le_M : S_AA ≤ M
    · linarith
    · push Not at hA_le_M
      have hM_nn : 0 ≤ M := by
        have h0 : 0 ≤ mat33RowSum E 0 := by rw [hr0]; linarith [hD_nn 0 0, hD_nn 1 1, hD_nn 2 2]
        exact h0.trans (le_trans (le_max_left _ _) (le_max_left _ _))
      have hSAA_pos : 0 < S_AA := lt_of_le_of_lt hM_nn hA_le_M
      have hquad : M * (S_AB - M) ≤ S_AA * (S_AB - S_AA) := by
        have h1 : 0 ≤ (S_AB - M - S_AA) * (S_AA - M) := mul_nonneg (by linarith) (by linarith)
        have h2 : S_AA * (S_AB - S_AA) - M * (S_AB - M) = (S_AB - M - S_AA) * (S_AA - M) := by ring
        linarith
      have hmul : S_AA * S_BB ≤ S_AA * (S_AB - S_AA) := hprod_M.trans hquad
      have hle := le_of_mul_le_mul_left hmul hSAA_pos
      linarith
  refine ⟨hsum_le, fun hAA_eq hBB_eq => ?_⟩
  have hM_eq : M = S_AB / 2 := by
    have hsq_id : M * (S_AB - M) = S_AB ^ 2 / 4 - (M - S_AB / 2) ^ 2 := by ring
    have h1 : (M - S_AB / 2) ^ 2 ≤ 0 := by rw [hAA_eq, hBB_eq, hsq_id] at hprod_M; linarith
    have h0 : (M - S_AB / 2) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hW1_eq : mat33W1 E = S_AB ^ 2 / 2 := by
    have h1 : S_AB ^ 2 / 2 ≤ mat33W1 E := by rw [hAA_eq, hBB_eq] at hprod_le; linarith
    have h2 : mat33W1 E ≤ S_AB ^ 2 / 2 := by
      have hM' : mat33MaxLine E = S_AB / 2 := hM_eq
      rw [hM'] at hmat_ub; linarith
    exact le_antisymm h2 h1
  have hzero := hmat_eq hM_eq hW1_eq
  rcases hzero with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by obtain ⟨v, hv⟩ := i; interval_cases v <;> simp
    rcases hi_cases with rfl | rfl | rfl
    · rw [hr0] at hi
      exact ⟨1, fun k => by fin_cases k <;> simp <;> linarith [hD_nn 0 0, hD_nn 1 1, hD_nn 2 2]⟩
    · rw [hr1] at hi
      let π : Equiv.Perm (Fin 3) :=
        { toFun := ![1, 2, 0], invFun := ![2, 0, 1],
          left_inv := fun k => by fin_cases k <;> rfl,
          right_inv := fun k => by fin_cases k <;> rfl }
      exact ⟨π, fun k => by fin_cases k <;> simp [π] <;> linarith [hD_nn 1 2, hD_nn 2 0, hD_nn 0 1]⟩
    · rw [hr2] at hi
      let π : Equiv.Perm (Fin 3) :=
        { toFun := ![2, 0, 1], invFun := ![1, 2, 0],
          left_inv := fun k => by fin_cases k <;> rfl,
          right_inv := fun k => by fin_cases k <;> rfl }
      exact ⟨π, fun k => by fin_cases k <;> simp [π] <;> linarith [hD_nn 2 1, hD_nn 0 2, hD_nn 1 0]⟩
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by obtain ⟨v, hv⟩ := j; interval_cases v <;> simp
    rcases hj_cases with rfl | rfl | rfl
    · rw [hc0] at hj
      let π : Equiv.Perm (Fin 3) :=
        { toFun := ![0, 2, 1], invFun := ![0, 2, 1],
          left_inv := fun k => by fin_cases k <;> rfl,
          right_inv := fun k => by fin_cases k <;> rfl }
      exact ⟨π, fun k => by fin_cases k <;> simp [π] <;> linarith [hD_nn 0 0, hD_nn 1 2, hD_nn 2 1]⟩
    · rw [hc1] at hj
      let π : Equiv.Perm (Fin 3) :=
        { toFun := ![2, 1, 0], invFun := ![2, 1, 0],
          left_inv := fun k => by fin_cases k <;> rfl,
          right_inv := fun k => by fin_cases k <;> rfl }
      exact ⟨π, fun k => by fin_cases k <;> simp [π] <;> linarith [hD_nn 1 1, hD_nn 2 0, hD_nn 0 2]⟩
    · rw [hc2] at hj
      let π : Equiv.Perm (Fin 3) :=
        { toFun := ![1, 0, 2], invFun := ![1, 0, 2],
          left_inv := fun k => by fin_cases k <;> rfl,
          right_inv := fun k => by fin_cases k <;> rfl }
      exact ⟨π, fun k => by fin_cases k <;> simp [π] <;> linarith [hD_nn 2 2, hD_nn 0 1, hD_nn 1 0]⟩

end CapsetPaper.PartII.KsDecomp
