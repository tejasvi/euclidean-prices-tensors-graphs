module

public import CapsetPaper.PartII.PropLComb
public import CapsetPaper.PartII.PropLAnal

/-!
# Proposition L: `L(C̄_{2m+1}) = L_m` for every `m ≥ 2`

"For every `m ≥ 2` and `n = 2m+1`, `L(C̄_n) = L_m = (m−1)(2m+3)²/(4(m+1))`."

Proof (as in the write-up): for a map `π` with classes of sizes `a_k`, the pair sums `c_k` of the
weights satisfy `c_k + t_k = a_k(n − a_k)` with `t_k ≥ 2` sides leaving a nonempty proper class
(`PropLComb`), so `c_k ≤ (m−1)(m+2) < L_m`.  In the second case of `ω`, `ω = max c_k < L_m`; in the
first case all classes are nonempty and `ω ≤ L_m` by the tripod identity, monotonicity and the
inequality `(*)` (`PropLAnal.omega_le`, `PropLAnal.star_ineq`).  The lower bound is Lemma 8.9
(`lemma_8_9`).  No preprint input is used.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset PropL

/-- `(m−1)(m+2) < L_m` (`L_m − (m−1)(m+2) = (m−1)/(4(m+1))`). -/
theorem maxcut_lt_Lm (m : ℕ) (hm : 2 ≤ m) : ((m : ℝ) - 1) * (m + 2) < Lm m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Lm
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- `a(2m+1−a) ≤ m(m+1)`. -/
theorem mul_sub_le_sq (m a : ℕ) (ha : a ≤ 2 * m + 1) : a * (2 * m + 1 - a) ≤ m * (m + 1) := by
  zify [ha]
  rcases le_or_gt a m with h | h
  · have h1 : (0 : ℤ) ≤ m - a := by omega
    have h2 : (0 : ℤ) ≤ m + 1 - a := by omega
    nlinarith [mul_nonneg h1 h2]
  · have h1 : (0 : ℤ) ≤ a - m - 1 := by omega
    have h2 : (0 : ℤ) ≤ a - m := by omega
    nlinarith [mul_nonneg h1 h2]

/-- The class sizes add up to `n`. -/
theorem classCard_sum {n : ℕ} (π : Fin n → Fin 3) :
    (univ.filter (π · = 0)).card + (univ.filter (π · = 1)).card + (univ.filter (π · = 2)).card = n := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have h : ∀ c : Fin 3, (if c = 0 then 1 else 0) + (if c = 1 then 1 else 0) +
      (if c = 2 then 1 else 0) = 1 := by decide
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- A class that is neither empty nor everything has at least two sides leaving it. -/
theorem two_le_sides_class {n : ℕ} (π : Fin n → Fin 3) (k : Fin 3)
    (h0 : 0 < (univ.filter (π · = k)).card) (h1 : (univ.filter (π · = k)).card < n) :
    2 ≤ sides (π · = k) := by
  obtain ⟨u, hu⟩ := Finset.card_pos.1 h0
  have hv : ∃ v, ¬ π v = k := by
    by_contra hall
    push Not at hall
    have : univ.filter (π · = k) = univ := Finset.filter_true_of_mem fun v _ => hall v
    rw [this, Finset.card_univ, Fintype.card_fin] at h1
    exact lt_irrefl _ h1
  obtain ⟨v, hv⟩ := hv
  exact two_le_sides (π · = k) (by simpa using hu) hv

/-- Bounds on a pair sum `c` with `c + t = a(n − a)`. -/
theorem pairSum_bounds (m : ℕ) (hm : 2 ≤ m) {c a t : ℕ} (h : c + t = a * (2 * m + 1 - a))
    (ha : a ≤ 2 * m + 1) (ht : 0 < a → a < 2 * m + 1 → 2 ≤ t) :
    (c : ℝ) ≤ ((m : ℝ) - 1) * (m + 2) ∧
      (0 < a → a < 2 * m + 1 → (c : ℝ) ≤ (a : ℝ) * (2 * m + 1 - a) - 2) := by
  have hle := mul_sub_le_sq m a ha
  have hcast : ((a * (2 * m + 1 - a) : ℕ) : ℝ) = (a : ℝ) * (2 * m + 1 - a) := by
    rw [Nat.cast_mul, Nat.cast_sub ha]; push_cast; ring
  have hm1 : ((m * (m + 1) : ℕ) : ℝ) = (m : ℝ) * (m + 1) := by push_cast; ring
  constructor
  · rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0; simp at h; rw [h.1]; push_cast
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    rcases lt_or_eq_of_le ha with hlt | heq
    · have h2 := ht hpos hlt
      have : c + 2 ≤ m * (m + 1) := by omega
      have : ((c + 2 : ℕ) : ℝ) ≤ ((m * (m + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      nlinarith
    · subst heq; simp at h; rw [h.1]; push_cast
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  · intro hpos hlt
    have h2 := ht hpos hlt
    have : c + 2 ≤ a * (2 * m + 1 - a) := by omega
    have : ((c + 2 : ℕ) : ℝ) ≤ ((a * (2 * m + 1 - a) : ℕ) : ℝ) := by exact_mod_cast this
    rw [hcast] at this
    push_cast at this
    linarith

/-- **Upper bound**: `ω(π) ≤ L_m` for every map `π : ℤ/(2m+1) → {0,1,2}`. -/
theorem omega_le_Lm (m : ℕ) (hm : 2 ≤ m) (π : Fin (2 * m + 1) → Fin 3) :
    ω (crossWeight (cycleCompl (2 * m + 1)) π 0 1) (crossWeight (cycleCompl (2 * m + 1)) π 0 2)
      (crossWeight (cycleCompl (2 * m + 1)) π 1 2) ≤ Lm m := by
  have hn : 3 ≤ 2 * m + 1 := by omega
  obtain ⟨e0, e1, e2⟩ := pairSum_add_sides hn π
  have hsum := classCard_sum π
  set x := crossWeight (cycleCompl (2 * m + 1)) π 0 1 with hx
  set y := crossWeight (cycleCompl (2 * m + 1)) π 0 2 with hy
  set z := crossWeight (cycleCompl (2 * m + 1)) π 1 2 with hz
  set a₀ := (univ.filter (π · = 0)).card with ha₀
  set a₁ := (univ.filter (π · = 1)).card with ha₁
  set a₂ := (univ.filter (π · = 2)).card with ha₂
  have b0 := pairSum_bounds m hm e0 (by omega) (two_le_sides_class π 0)
  have b1 := pairSum_bounds m hm e1 (by omega) (two_le_sides_class π 1)
  have b2 := pairSum_bounds m hm e2 (by omega) (two_le_sides_class π 2)
  have hlt := maxcut_lt_Lm m hm
  push_cast at b0 b1 b2
  refine omega_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by linarith [b0.1]) (by linarith [b1.1]) (by linarith [b2.1]) fun hg => ?_
  obtain ⟨hx0, hy0, hz0, -, -, -⟩ := generic_facts (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hg
  -- all classes are nonempty
  have hxn : 0 < x := by exact_mod_cast hx0
  have hyn : 0 < y := by exact_mod_cast hy0
  have hzn : 0 < z := by exact_mod_cast hz0
  have p0 : 0 < a₀ := by
    rcases Nat.eq_zero_or_pos a₀ with h | h
    · rw [h] at e0; simp at e0; omega
    · exact h
  have p1 : 0 < a₁ := by
    rcases Nat.eq_zero_or_pos a₁ with h | h
    · rw [h] at e1; simp at e1; omega
    · exact h
  have p2 : 0 < a₂ := by
    rcases Nat.eq_zero_or_pos a₂ with h | h
    · rw [h] at e2; simp at e2; omega
    · exact h
  have c0 := b0.2 p0 (by omega)
  have c1 := b1.2 p1 (by omega)
  have c2 := b2.2 p2 (by omega)
  have hstar := star_ineq m hm a₀ a₁ a₂ p0 p1 p2 hsum
  have m0 : √(Lm m - ((a₀ : ℝ) * (2 * m + 1 - a₀) - 2)) ≤ √(Lm m - ((x : ℝ) + y)) :=
    Real.sqrt_le_sqrt (by linarith)
  have m1 : √(Lm m - ((a₁ : ℝ) * (2 * m + 1 - a₁) - 2)) ≤ √(Lm m - ((x : ℝ) + z)) :=
    Real.sqrt_le_sqrt (by linarith)
  have m2 : √(Lm m - ((a₂ : ℝ) * (2 * m + 1 - a₂) - 2)) ≤ √(Lm m - ((y : ℝ) + z)) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- **Proposition L**: `L(C̄_{2m+1}) = L_m` for every `m ≥ 2`. -/
theorem propL (m : ℕ) (hm : 2 ≤ m) : L (cycleCompl (2 * m + 1)) = Lm m := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun π _ => omega_le_Lm m hm π
  · obtain ⟨-, hge, heq⟩ := lemma_8_9 m hm
    rw [← heq]
    exact hge

end CapsetPaper.PartII

end

#print axioms CapsetPaper.PartII.propL
