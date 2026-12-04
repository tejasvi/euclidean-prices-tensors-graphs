module

public import CapsetPaper.PartIII.Proofs.B45Normal

/-!
# Part III proofs: Theorem 9.3 and Corollary 9.4 from `B45Unsat`
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

theorem thm_9_3 : Thm_9_3 := by
  intro hB
  exact ⟨fun h => not_good_4_5 hB (thm_9_3_equiv.1 h), not_good_4_5 hB⟩

lemma goodBox_lift {n k : ℕ} (hn : 1 ≤ n) (h : IsGoodBox (cubeSides n k)) :
    ∀ j, IsGoodBox (cubeSides n (k + j))
  | 0 => h
  | j + 1 => goodBox_succ hn (goodBox_lift hn h j)

lemma good4_iff (hB : B45Unsat) (k : ℕ) : IsGoodBox (cubeSides 4 k) ↔ 6 ≤ k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have := goodBox_lift (n := 4) (by norm_num) h (5 - k)
    rw [show k + (5 - k) = 5 by omega] at this
    exact not_good_4_5 hB this
  · exact cor_9_4_if k

/-- `(2^k + 1)^6 ≤ 65^k` for `k ≥ 6`. -/
lemma pow_six_le (k : ℕ) (hk : 6 ≤ k) : (2 ^ k + 1) ^ 6 ≤ 65 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc (2 ^ (k + 1) + 1) ^ 6 ≤ (2 * (2 ^ k + 1)) ^ 6 := by
          apply Nat.pow_le_pow_left; rw [pow_succ]; omega
      _ = 64 * (2 ^ k + 1) ^ 6 := by ring
      _ ≤ 64 * 65 ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ 65 ^ (k + 1) := by rw [pow_succ]; omega

lemma rpow_bound (k : ℕ) (hk : 6 ≤ k) :
    ((2 : ℝ) ^ k + 1) ^ ((1 : ℝ) / k) ≤ (65 : ℝ) ^ ((1 : ℝ) / 6) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx : (0 : ℝ) ≤ (2 : ℝ) ^ k + 1 := by positivity
  have h6k : (0 : ℝ) < 6 * k := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) h6k, ← Real.rpow_mul hx,
    ← Real.rpow_mul (by norm_num)]
  have e1 : (1 : ℝ) / k * (6 * k) = 6 := by field_simp
  have e2 : (1 : ℝ) / 6 * (6 * k) = k := by field_simp
  rw [e1, e2, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have := pow_six_le k hk
  exact_mod_cast this

theorem cor_9_4 : Cor_9_4 := by
  intro hB
  refine ⟨good4_iff hB, fun k => ?_, rpow_bound⟩
  rw [← good4_iff hB k]
  exact orthant_iff_good (n := 4) (k := k) (by norm_num)

end CapsetPaper.Shannon
