module

public import CapsetPaper.PartIII.Stars.BaseSkels
public import CapsetPaper.PartIII.Stars.BinPart
public import CapsetPaper.PartIII.Stars.Correspond
public import CapsetPaper.PartIII.Stars.Main
public import CapsetPaper.PartIII.Stars.SmallTheta

/-!
# Theorems 9.16 and 9.17 and Corollary 9.18: proofs

* `thm_9_16`: applies `chain_expand` to `b3335Rows` (Table 8) for `n = 5` and `n = 6`, giving
  `x^{10} = 16 x^3 + 897` and `x^{14} = 128 x^4 + 14337`, with exact rational root brackets and the
  comparison with Zhu's values.
* `thm_9_17`: applies `chain_expand` to `b33458Rows` (Table 9) for every `n ≥ 5`, using
  `fact_zhuF_one` (`f_n(1) = r_n`), giving `x^{r_n} = 2^{r_n - 4 - m} x^m + 2^{r_n} + 1 - 2^{r_n - 4}`
  (`m = f_n(8)`) and the strict bound `Θ(C̄_{2n+1}) > (2^{r_n} + 1)^{1/r_n}`.
* `cor_9_18`: combines `theta_cbar3` (`n = 1`), `theta_cbar5` (`n = 2`, Lovász), `theta_cbar7_ge`
  (`n = 3`), `thm_9_13` (`n = 4`) and `thm_9_17` (`n ≥ 5`).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-! ## Helpers -/

theorem rpow_bracket {M lo hi : ℝ} {d : ℕ} (hd : d ≠ 0) (hM : 0 ≤ M) (hhi : 0 ≤ hi)
    (h1 : lo ^ d ≤ M) (h2 : M < hi ^ d) :
    lo ≤ M ^ ((1 : ℝ) / (d : ℝ)) ∧ M ^ ((1 : ℝ) / (d : ℝ)) < hi := by
  have hMd : 0 ≤ M ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hM _
  have hpow : (M ^ ((1 : ℝ) / (d : ℝ))) ^ d = M := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hM hd
  constructor
  · by_contra h
    have hlt : M ^ ((1 : ℝ) / (d : ℝ)) < lo := lt_of_not_ge h
    have h' := pow_lt_pow_left₀ hlt hMd hd
    rw [hpow] at h'
    linarith
  · by_contra h
    have hle : hi ≤ M ^ ((1 : ℝ) / (d : ℝ)) := le_of_not_gt h
    have h' := pow_le_pow_left₀ hhi hle d
    rw [hpow] at h'
    linarith

theorem two_lt_zhu {K : ℕ} (hK : 1 ≤ K) : (2 : ℝ) < ((2 : ℝ) ^ K + 1) ^ ((1 : ℝ) / (K : ℝ)) := by
  have hK0 : K ≠ 0 := by omega
  have hM : (0 : ℝ) ≤ (2 : ℝ) ^ K + 1 := by positivity
  have hpow : (((2 : ℝ) ^ K + 1) ^ ((1 : ℝ) / (K : ℝ))) ^ K = (2 : ℝ) ^ K + 1 := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hM hK0
  by_contra h
  have hle : ((2 : ℝ) ^ K + 1) ^ ((1 : ℝ) / (K : ℝ)) ≤ 2 := le_of_not_gt h
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hM _) hle K
  rw [hpow] at h'
  linarith

theorem zhu_lt_root {K m N c0 : ℕ} (hm : 1 ≤ m) (hmK : m < K) (hN : 1 ≤ N)
    (heq : N * 2 ^ m + c0 = 2 ^ K + 1) {r : ℝ} (hr : 0 < r)
    (hroot : r ^ K = (N : ℝ) * r ^ m + (c0 : ℝ)) :
    ((2 : ℝ) ^ K + 1) ^ ((1 : ℝ) / (K : ℝ)) < r := by
  have hK0 : K ≠ 0 := by omega
  have hM : (0 : ℝ) ≤ (2 : ℝ) ^ K + 1 := by positivity
  let z : ℝ := ((2 : ℝ) ^ K + 1) ^ ((1 : ℝ) / (K : ℝ))
  have hz2 : 2 < z := two_lt_zhu (by omega)
  have hzK : z ^ K = (2 : ℝ) ^ K + 1 := by
    dsimp only [z]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hM hK0
  have hzm : (2 : ℝ) ^ m < z ^ m := pow_lt_pow_left₀ hz2 (by norm_num) (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have heqR : (N : ℝ) * (2 : ℝ) ^ m + (c0 : ℝ) = (2 : ℝ) ^ K + 1 := by exact_mod_cast heq
  have hlt : z ^ K < (N : ℝ) * z ^ m + (c0 : ℝ) := by
    rw [hzK, ← heqR]
    nlinarith
  exact lt_root_uniform (by positivity) (by positivity) hmK.le hr hroot (by linarith) hlt

/-! ## Theorem 9.16 (`q = 11` and `q = 13`) -/

theorem zhuF_b3335_five :
    (∑ i : Fin 4, zhuF 5 (b3335Sides i)) = 10 ∧ zhuF 5 (b3335Sides 0) = 3 := by
  have h5 : zhuF 5 5 = 1 := zhuF_of_le (by norm_num)
  have h6 : zhuF 5 6 = 1 := zhuF_of_le (by norm_num)
  have h8 : zhuF 5 8 = 1 := zhuF_of_le (by norm_num)
  have h4 : zhuF 5 4 = 2 := by rw [zhuF_rec (by norm_num) (by norm_num), h5, h8]
  have h3 : zhuF 5 3 = 3 := by rw [zhuF_rec (by norm_num) (by norm_num), h4, h6]
  refine ⟨?_, by exact h3⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, b3335Sides]
  change zhuF 5 3 + (zhuF 5 3 + (zhuF 5 3 + zhuF 5 5)) = 10
  omega

theorem zhuF_b3335_six :
    (∑ i : Fin 4, zhuF 6 (b3335Sides i)) = 14 ∧ zhuF 6 (b3335Sides 0) = 4 := by
  have h6 : zhuF 6 6 = 1 := zhuF_of_le (by norm_num)
  have h8 : zhuF 6 8 = 1 := zhuF_of_le (by norm_num)
  have h10 : zhuF 6 10 = 1 := zhuF_of_le (by norm_num)
  have h5 : zhuF 6 5 = 2 := by rw [zhuF_rec (by norm_num) (by norm_num), h6, h10]
  have h4 : zhuF 6 4 = 3 := by rw [zhuF_rec (by norm_num) (by norm_num), h5, h8]
  have h3 : zhuF 6 3 = 4 := by rw [zhuF_rec (by norm_num) (by norm_num), h4, h6]
  refine ⟨?_, by exact h3⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, b3335Sides]
  change zhuF 6 3 + (zhuF 6 3 + (zhuF 6 3 + zhuF 6 5)) = 14
  omega

theorem b3335_rec {n K m : ℕ} (hn : 1 ≤ n)
    (hK : (∑ i : Fin 4, zhuF n (b3335Sides i)) = K) (hm : zhuF n (b3335Sides 0) = m)
    (hmK : 3 + m ≤ K) :
    ∀ t : ℕ, (2 ^ K + 1 - 2 ^ (K - 3)) * alphaPow (2 * n + 1) t +
        2 ^ (K - 3 - m) * alphaPow (2 * n + 1) (t + m) ≤
      alphaPow (2 * n + 1) (t + K) := by
  have hpos : ∀ i : Fin 4, 1 ≤ b3335Sides i := by decide
  obtain ⟨ι', κ', _, _, _, S', P', J', hS', hF', hcι, hcJ, hcκ⟩ :=
    chain_expand hn _ b3335Sides _ _ {(0 : Fin 4)} rfl hpos b3335_isSkel b3335_line
  rw [hK] at hcι
  rw [Finset.sum_singleton, hm] at hcJ
  rw [Fintype.card_fin, Finset.card_singleton, Fintype.card_unique (α := Unit), one_mul, hcι, hcJ] at hcκ
  have hκ : Fintype.card κ' = 2 ^ (K - 3 - m) := by
    have e : K - m = (K - 3 - m) + 3 := by omega
    rw [e, pow_add] at hcκ
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2 ^ 3) hcκ
  intro t
  have hsum := skel_family_sum hn hS' hF' t
  have hsub := biUnion_subset_family hF'
  have hU : (Finset.univ.biUnion P').card = 2 ^ (K - 3) := by
    rw [card_biUnion_family hF', Finset.sum_const, Finset.card_univ, smul_eq_mul, hκ, hcJ, ← pow_add]
    congr 1
    omega
  have hUle : 2 ^ (K - 3) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiff : (S' \ Finset.univ.biUnion P').card + 1 = 2 ^ K + 1 - 2 ^ (K - 3) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS'.1, hcι, hU]
    omega
  rw [hdiff, Finset.sum_const, Finset.card_univ, smul_eq_mul, hκ, hcJ, hcι] at hsum
  exact hsum

/-- **Theorem 9.16**. -/
theorem thm_9_16 : Thm_9_16 := by
  have hrec11 : ∀ t : ℕ, 897 * alphaPow 11 t + 16 * alphaPow 11 (t + 3) ≤ alphaPow 11 (t + 10) := by
    have h := b3335_rec (n := 5) (by norm_num) zhuF_b3335_five.1 zhuF_b3335_five.2 (by norm_num)
    simpa using h
  have hrec13 : ∀ t : ℕ,
      14337 * alphaPow 13 t + 128 * alphaPow 13 (t + 4) ≤ alphaPow 13 (t + 14) := by
    have h := b3335_rec (n := 6) (by norm_num) zhuF_b3335_six.1 zhuF_b3335_six.2 (by norm_num)
    simpa using h
  have hz11 : (200019522 / 10 ^ 8 : ℝ) ≤ (1025 : ℝ) ^ ((1 : ℝ) / 10) ∧
      (1025 : ℝ) ^ ((1 : ℝ) / 10) < 200019523 / 10 ^ 8 := by
    simpa using rpow_bracket (d := 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : ((200019522 / 10 ^ 8 : ℝ)) ^ 10 ≤ 1025)
      (by norm_num : (1025 : ℝ) < (200019523 / 10 ^ 8) ^ 10)
  have hz13 : (200000871 / 10 ^ 8 : ℝ) ≤ (16385 : ℝ) ^ ((1 : ℝ) / 14) ∧
      (16385 : ℝ) ^ ((1 : ℝ) / 14) < 200000872 / 10 ^ 8 := by
    simpa using rpow_bracket (d := 14) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : ((200000871 / 10 ^ 8 : ℝ)) ^ 14 ≤ 16385)
      (by norm_num : (16385 : ℝ) < (200000872 / 10 ^ 8) ^ 14)
  refine ⟨hrec11, root_uniform_exu (by norm_num) (by norm_num) (by norm_num) (by norm_num), hz11,
    fun r hr hroot => ?_,
    hrec13, root_uniform_exu (by norm_num) (by norm_num) (by norm_num) (by norm_num), hz13,
    fun r hr hroot => ?_⟩
  · refine ⟨theta_ge_uniform (n := 5) (by norm_num) (by norm_num) hrec11 r hr (by norm_num; exact hroot),
      lt_root_uniform (by norm_num) (by norm_num) (by norm_num) hr hroot (by norm_num) (by norm_num),
      root_lt_uniform (by norm_num) (by norm_num) (by norm_num) hr hroot (by norm_num) (by norm_num),
      ?_⟩
    have hz := zhu_lt_root (K := 10) (m := 3) (N := 16) (c0 := 897)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr (by norm_num; exact hroot)
    rwa [show ((2 : ℝ) ^ 10 + 1) ^ ((1 : ℝ) / ((10 : ℕ) : ℝ)) = (1025 : ℝ) ^ ((1 : ℝ) / 10) by
      norm_num] at hz
  · refine ⟨theta_ge_uniform (n := 6) (by norm_num) (by norm_num) hrec13 r hr (by norm_num; exact hroot),
      lt_root_uniform (by norm_num) (by norm_num) (by norm_num) hr hroot (by norm_num) (by norm_num),
      root_lt_uniform (by norm_num) (by norm_num) (by norm_num) hr hroot (by norm_num) (by norm_num),
      ?_⟩
    have hz := zhu_lt_root (K := 14) (m := 4) (N := 128) (c0 := 14337)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr (by norm_num; exact hroot)
    rwa [show ((2 : ℝ) ^ 14 + 1) ^ ((1 : ℝ) / ((14 : ℕ) : ℝ)) = (16385 : ℝ) ^ ((1 : ℝ) / 14) by
      norm_num] at hz

/-! ## Theorem 9.17 (every `n ≥ 5`) -/

theorem sum_b33458_eq_zhuR {n : ℕ} (hn : 5 ≤ n) :
    (∑ i : Fin 5, zhuF n (b33458Sides i)) = zhuR n := by
  have hsum : (∑ i : Fin 5, zhuF n (b33458Sides i)) =
      zhuF n 3 + zhuF n 3 + zhuF n 4 + zhuF n 5 + zhuF n 8 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, b33458Sides]
    change zhuF n 3 + (zhuF n 3 + (zhuF n 4 + (zhuF n 5 + zhuF n 8))) = _
    omega
  have h4 : zhuF n 4 = zhuF n 5 + zhuF n 8 := zhuF_rec (by norm_num) (by omega)
  have h2 : zhuF n 2 = zhuF n 3 + zhuF n 4 := zhuF_rec (by norm_num) (by omega)
  have h1 : zhuF n 1 = zhuF n 2 + zhuF n 2 := zhuF_rec (by norm_num) (by omega)
  rw [hsum, ← fact_zhuF_one n (by omega)]
  omega

theorem four_add_zhuF8_le {n : ℕ} (hn : 5 ≤ n) : 4 + zhuF n 8 ≤ zhuR n := by
  have hsum := sum_b33458_eq_zhuR hn
  have h5 : (∑ i : Fin 5, zhuF n (b33458Sides i)) =
      zhuF n 3 + zhuF n 3 + zhuF n 4 + zhuF n 5 + zhuF n 8 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, b33458Sides]
    change zhuF n 3 + (zhuF n 3 + (zhuF n 4 + (zhuF n 5 + zhuF n 8))) = _
    omega
  have p3 := zhuF_pos n 3 (by norm_num)
  have p4 := zhuF_pos n 4 (by norm_num)
  have p5 := zhuF_pos n 5 (by norm_num)
  omega

/-- **Theorem 9.17**. -/
theorem thm_9_17 : Thm_9_17 := by
  intro n hn
  have hpos : ∀ i : Fin 5, 1 ≤ b33458Sides i := by decide
  have hK := sum_b33458_eq_zhuR hn
  have h4m := four_add_zhuF8_le hn
  have hm1 : 1 ≤ zhuF n 8 := zhuF_pos n 8 (by norm_num)
  have hmK : zhuF n 8 < zhuR n := by omega
  obtain ⟨ι', κ', _, _, _, S', P', J', hS', hF', hcι, hcJ, hcκ⟩ :=
    chain_expand (by omega : 1 ≤ n) _ b33458Sides _ _ {(4 : Fin 5)} rfl hpos
      b33458_isSkel b33458_line
  rw [hK] at hcι
  rw [Finset.sum_singleton] at hcJ
  change J'.card = zhuF n 8 at hcJ
  rw [Fintype.card_fin, Finset.card_singleton, Fintype.card_unique (α := Unit), one_mul, hcι, hcJ] at hcκ
  have hκ : Fintype.card κ' = 2 ^ (zhuR n - 4 - zhuF n 8) := by
    have e : zhuR n - zhuF n 8 = (zhuR n - 4 - zhuF n 8) + 4 := by omega
    rw [e, pow_add] at hcκ
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2 ^ 4) hcκ
  have hUle : 2 ^ (zhuR n - 4) ≤ 2 ^ zhuR n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrec : ∀ t : ℕ, (2 ^ zhuR n + 1 - 2 ^ (zhuR n - 4)) * alphaPow (2 * n + 1) t +
      2 ^ (zhuR n - 4 - zhuF n 8) * alphaPow (2 * n + 1) (t + zhuF n 8) ≤
      alphaPow (2 * n + 1) (t + zhuR n) := by
    intro t
    have hsum := skel_family_sum (by omega : 1 ≤ n) hS' hF' t
    have hsub := biUnion_subset_family hF'
    have hU : (Finset.univ.biUnion P').card = 2 ^ (zhuR n - 4) := by
      rw [card_biUnion_family hF', Finset.sum_const, Finset.card_univ, smul_eq_mul, hκ, hcJ,
        ← pow_add]
      congr 1
      omega
    have hdiff : (S' \ Finset.univ.biUnion P').card + 1 = 2 ^ zhuR n + 1 - 2 ^ (zhuR n - 4) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS'.1, hcι, hU]
      omega
    rw [hdiff, Finset.sum_const, Finset.card_univ, smul_eq_mul, hκ, hcJ, hcι] at hsum
    exact hsum
  have hc0_cast : ((2 ^ zhuR n + 1 - 2 ^ (zhuR n - 4) : ℕ) : ℝ) =
      (2 : ℝ) ^ zhuR n + 1 - (2 : ℝ) ^ (zhuR n - 4) := by
    rw [Nat.cast_sub (by omega : 2 ^ (zhuR n - 4) ≤ 2 ^ zhuR n + 1)]
    push_cast
    rfl
  have hc0_pos : (0 : ℝ) < (2 : ℝ) ^ zhuR n + 1 - (2 : ℝ) ^ (zhuR n - 4) := by
    rw [← hc0_cast]
    exact_mod_cast (by omega : 0 < 2 ^ zhuR n + 1 - 2 ^ (zhuR n - 4))
  have hexu := root_uniform_exu (K := zhuR n) (m := zhuF n 8)
    (N := (2 : ℝ) ^ (zhuR n - 4 - zhuF n 8)) (c0 := (2 : ℝ) ^ zhuR n + 1 - (2 : ℝ) ^ (zhuR n - 4))
    (by positivity) hc0_pos hmK hm1
  have hbound : ∀ r : ℝ, 0 < r →
      r ^ zhuR n = (2 : ℝ) ^ (zhuR n - 4 - zhuF n 8) * r ^ zhuF n 8 +
        ((2 : ℝ) ^ zhuR n + 1 - (2 : ℝ) ^ (zhuR n - 4)) →
      r ≤ shannonCapacity (Cbar (2 * n + 1)) ∧ ((2 : ℝ) ^ zhuR n + 1) ^ ((1 : ℝ) / zhuR n) < r := by
    intro r hr hroot
    have hroot' : r ^ zhuR n = ((2 ^ (zhuR n - 4 - zhuF n 8) : ℕ) : ℝ) * r ^ zhuF n 8 +
        ((2 ^ zhuR n + 1 - 2 ^ (zhuR n - 4) : ℕ) : ℝ) := by
      rw [hc0_cast]
      push_cast
      exact hroot
    have heq : 2 ^ (zhuR n - 4 - zhuF n 8) * 2 ^ zhuF n 8 +
        (2 ^ zhuR n + 1 - 2 ^ (zhuR n - 4)) = 2 ^ zhuR n + 1 := by
      rw [← pow_add, show zhuR n - 4 - zhuF n 8 + zhuF n 8 = zhuR n - 4 by omega]
      omega
    exact ⟨theta_ge_uniform hm1 hmK hrec r hr hroot',
      zhu_lt_root hm1 hmK (Nat.two_pow_pos _) heq hr hroot'⟩
  have hlt : ((2 : ℝ) ^ zhuR n + 1) ^ ((1 : ℝ) / zhuR n) < shannonCapacity (Cbar (2 * n + 1)) := by
    obtain ⟨r₀, ⟨hr₀, hroot₀⟩, -⟩ := hexu
    exact lt_of_lt_of_le (hbound r₀ hr₀ hroot₀).2 (hbound r₀ hr₀ hroot₀).1
  exact ⟨hlt, h4m, hrec, hexu, hbound⟩

/-! ## Corollary 9.18 -/

theorem zhuR_small : zhuR 1 = 1 ∧ zhuR 2 = 2 ∧ zhuR 3 = 4 ∧ zhuR 4 = 6 := by
  have h1 := fact_zhuF_one 1 (by norm_num)
  have h2 := fact_zhuF_one 2 (by norm_num)
  have h3 := fact_zhuF_one 3 (by norm_num)
  have h4 := fact_zhuF_one 4 (by norm_num)
  have v1 : zhuF 1 1 = 1 := zhuF_of_le (by norm_num)
  have v2 : zhuF 2 1 = 2 := by
    rw [zhuF_rec (by norm_num) (by norm_num), zhuF_of_le (by norm_num)]
  have v3 : zhuF 3 1 = 4 := by
    have a2 : zhuF 3 2 = 2 := by
      rw [zhuF_rec (by norm_num) (by norm_num), zhuF_of_le (by norm_num), zhuF_of_le (by norm_num)]
    rw [zhuF_rec (by norm_num) (by norm_num), a2]
  have v4 : zhuF 4 1 = 6 := by
    have a3 : zhuF 4 3 = 2 := by
      rw [zhuF_rec (by norm_num) (by norm_num), zhuF_of_le (by norm_num), zhuF_of_le (by norm_num)]
    have a2 : zhuF 4 2 = 3 := by
      rw [zhuF_rec (by norm_num) (by norm_num), a3, zhuF_of_le (by norm_num)]
    rw [zhuF_rec (by norm_num) (by norm_num), a2]
  omega

/-- **Corollary 9.18**. -/
theorem cor_9_18 : Cor_9_18 := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := zhuR_small
  constructor
  · intro n hn1 hn2
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [hr1, theta_cbar3]
      norm_num
    · rw [hr2, theta_cbar5]
      rw [Real.sqrt_eq_rpow]
      norm_num
  · intro n hn3
    by_cases h5 : 5 ≤ n
    · exact (thm_9_17 n h5).1
    · have hcases : n = 3 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl
      · rw [hr3]
        have hlt : (17 : ℝ) ^ ((1 : ℝ) / 4) < (35 : ℝ) ^ ((1 : ℝ) / 5) := by
          have h1 : 0 ≤ (17 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
          have h2 : 0 ≤ (35 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg (by norm_num) _
          have p1 : ((17 : ℝ) ^ ((1 : ℝ) / 4)) ^ 20 = (17 : ℝ) ^ 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have p2 : ((35 : ℝ) ^ ((1 : ℝ) / 5)) ^ 20 = (35 : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          by_contra h
          have hle : (35 : ℝ) ^ ((1 : ℝ) / 5) ≤ (17 : ℝ) ^ ((1 : ℝ) / 4) := le_of_not_gt h
          have h' := pow_le_pow_left₀ h2 hle 20
          rw [p1, p2] at h'
          norm_num at h'
        have hnorm : ((2 : ℝ) ^ 4 + 1) ^ ((1 : ℝ) / (4 : ℕ)) = (17 : ℝ) ^ ((1 : ℝ) / 4) := by
          norm_num
        rw [hnorm]
        exact lt_of_lt_of_le hlt theta_cbar7_ge
      · rw [hr4]
        obtain ⟨-, -, -, -, ⟨r9, ⟨hr9, hr9eq⟩, -⟩, -, hrest⟩ := thm_9_13
        obtain ⟨hle, hgt, -, -⟩ := hrest r9 hr9 hr9eq
        have hnorm : ((2 : ℝ) ^ 6 + 1) ^ ((1 : ℝ) / (6 : ℕ)) = (65 : ℝ) ^ ((1 : ℝ) / 6) := by
          norm_num
        rw [hnorm]
        exact lt_of_lt_of_le hgt hle

end CapsetPaper.Shannon
