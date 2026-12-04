module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Zorn

/-!
# Strassen preorders on commutative semirings: definitions

The abstract setting of Strassen's spectral theorem (Strassen 1988, §2; Zuiddam's thesis, Ch. 2):
a commutative semiring `S` with a relation `P : S → S → Prop` (we keep `P` explicit because the
proof compares many relations on the same semiring).

* `IsCompat P` — `P` is a preorder compatible with `+` and `·`.
* `IsStrassen P` — moreover `0 ≤ x`, `1 ≤ x` for `x ≠ 0`, every `x` is below some natural number,
  and `n + 1 ≰ n` for naturals (so `ℕ → S` is an order embedding).
* `rk P x = min {n : ℕ | P x n}` (the rank) and
  `ark P x = inf_{m ≥ 1} rk P (x^m)^{1/m}` (the asymptotic rank), in the same form as
  `Tensor.asymptoticRank`.
-/

@[expose] public section

namespace CapsetPaper.Strassen

universe v

variable {S : Type v} [CommSemiring S]

/-- `P` is a preorder on `S` compatible with addition and multiplication. -/
structure IsCompat (P : S → S → Prop) : Prop where
  refl : ∀ x, P x x
  trans : ∀ x y z, P x y → P y z → P x z
  add_right : ∀ x y z, P x y → P (x + z) (y + z)
  mul_right : ∀ x y z, P x y → P (x * z) (y * z)

/-- A **Strassen preorder** (in the form used for tensors): a compatible preorder with `0 ≤ x`,
`1 ≤ x` for `x ≠ 0`, every element below a natural number, and `n + 1 ≰ n` for `n ∈ ℕ`. -/
structure IsStrassen (P : S → S → Prop) : Prop extends IsCompat P where
  nonneg : ∀ x, P 0 x
  one_le : ∀ x, x ≠ 0 → P 1 x
  le_nat : ∀ x, ∃ n : ℕ, P x n
  nat_strict : ∀ n : ℕ, ¬ P ((n : S) + 1) n

/-- The **rank** `rk P x = min {n : ℕ | x ≤ n}` (`0` if there is no such `n`). -/
noncomputable def rk (P : S → S → Prop) (x : S) : ℕ := sInf {n : ℕ | P x n}

/-- The **asymptotic rank** `inf_{m ≥ 1} rk P (x^m)^{1/m}`. -/
noncomputable def ark (P : S → S → Prop) (x : S) : ℝ :=
  sInf ((fun m : ℕ => ((rk P (x ^ m) : ℕ) : ℝ) ^ ((m : ℝ)⁻¹)) '' Set.Ici 1)

namespace IsCompat

variable {P : S → S → Prop} (hP : IsCompat P)
include hP

set_option linter.unusedSectionVars false in
theorem congr {x y x' y' : S} (h : P x y) (hx : x = x') (hy : y = y') : P x' y' :=
  hx ▸ hy ▸ h

theorem trans' {x y y' z : S} (h₁ : P x y) (h₂ : P y' z) (hy : y = y') : P x z :=
  hP.trans _ _ _ h₁ (hy ▸ h₂)

theorem add_left {x y : S} (z : S) (h : P x y) : P (z + x) (z + y) := by
  have := hP.add_right x y z h
  rwa [add_comm x, add_comm y] at this

theorem mul_left {x y : S} (z : S) (h : P x y) : P (z * x) (z * y) := by
  have := hP.mul_right x y z h
  rwa [mul_comm x, mul_comm y] at this

theorem add_both {x y x' y' : S} (h : P x y) (h' : P x' y') : P (x + x') (y + y') :=
  hP.trans _ _ _ (hP.add_right _ _ x' h) (hP.add_left y h')

theorem mul_both {x y x' y' : S} (h : P x y) (h' : P x' y') : P (x * x') (y * y') :=
  hP.trans _ _ _ (hP.mul_right _ _ x' h) (hP.mul_left y h')

theorem pow_mono {x y : S} (h : P x y) (n : ℕ) : P (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using hP.refl 1
  | succ n ih => simpa [pow_succ] using hP.mul_both ih h

theorem le_add_of_nonneg (hnn : ∀ x, P 0 x) (x y : S) : P x (x + y) := by
  simpa using hP.add_left x (hnn y)

theorem nat_mono (hnn : ∀ x, P 0 x) {m n : ℕ} (h : m ≤ n) : P (m : S) (n : S) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hP.le_add_of_nonneg hnn (m : S) (k : S)

end IsCompat

namespace IsStrassen

variable {P : S → S → Prop} (hP : IsStrassen P)
include hP

theorem nat_le {m n : ℕ} (h : P (m : S) (n : S)) : m ≤ n := by
  by_contra hmn
  push Not at hmn
  have h1 : P ((n : S) + 1) (m : S) := by
    have := hP.toIsCompat.nat_mono hP.nonneg (Nat.succ_le_of_lt hmn)
    simpa using this
  exact hP.nat_strict n (hP.trans _ _ _ h1 h)

theorem nat_le_iff {m n : ℕ} : P (m : S) (n : S) ↔ m ≤ n :=
  ⟨hP.nat_le, hP.toIsCompat.nat_mono hP.nonneg⟩

theorem rk_spec (x : S) : P x (rk P x) :=
  Nat.sInf_mem (s := {n : ℕ | P x n}) (hP.le_nat x)

end IsStrassen

theorem rk_le {P : S → S → Prop} {x : S} {n : ℕ} (h : P x n) : rk P x ≤ n :=
  Nat.sInf_le h

theorem ark_nonneg (P : S → S → Prop) (x : S) : 0 ≤ ark P x :=
  le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ (by
    rintro _ ⟨m, -, rfl⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem ark_le_rk_rpow (P : S → S → Prop) (x : S) {m : ℕ} (hm : 1 ≤ m) :
    ark P x ≤ ((rk P (x ^ m) : ℕ) : ℝ) ^ ((m : ℝ)⁻¹) :=
  csInf_le ⟨0, by
    rintro _ ⟨m, -, rfl⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ ⟨m, hm, rfl⟩

/-- `ark P x ^ m ≤ N` whenever `x^m ≤ N` (`m ≥ 1`). -/
theorem ark_pow_le {P : S → S → Prop} {x : S} {m N : ℕ} (hm : 1 ≤ m) (h : P (x ^ m) N) :
    ark P x ^ m ≤ N := by
  have hm0 : m ≠ 0 := by omega
  have h1 : ark P x ≤ ((N : ℕ) : ℝ) ^ ((m : ℝ)⁻¹) :=
    (ark_le_rk_rpow P x hm).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast rk_le h) (inv_nonneg.2 (Nat.cast_nonneg _)))
  calc ark P x ^ m ≤ (((N : ℕ) : ℝ) ^ ((m : ℝ)⁻¹)) ^ m :=
        pow_le_pow_left₀ (ark_nonneg P x) h1 m
    _ = N := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm0

/-- An elementary fact used twice: if `A^j ≤ k B^j` for all `j`, then `A ≤ B`
(`B ≥ 0`). -/
theorem le_of_pow_le_mul_pow {A B k : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : ℕ, A ^ j ≤ k * B ^ j) : A ≤ B := by
  by_contra hAB
  push Not at hAB
  rcases hB.eq_or_lt with hB0 | hBpos
  · have := h 1
    rw [← hB0] at this
    simp at this
    linarith
  · have h1 : 1 < A / B := (one_lt_div hBpos).2 hAB
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt k h1
    have h2 := h j
    rw [div_pow] at hj
    have hBj : 0 < B ^ j := pow_pos hBpos j
    rw [lt_div_iff₀ hBj] at hj
    linarith

/-- Rationals `m / n` with natural `m, n` (`n > 0`) are dense in `[0, ∞)`. -/
theorem exists_nat_div_btwn {α β : ℝ} (h0 : 0 ≤ α) (h : α < β) :
    ∃ m n : ℕ, 0 < n ∧ α < (m : ℝ) / n ∧ (m : ℝ) / n < β := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  set n : ℕ := k + 1 with hn
  have hnpos : (0 : ℝ) < n := by rw [hn]; push_cast; linarith
  refine ⟨⌊α * n⌋₊ + 1, n, Nat.succ_pos k, ?_, ?_⟩
  · rw [lt_div_iff₀ hnpos]
    have := Nat.lt_floor_add_one (α * n)
    push_cast
    linarith
  · have h1 : (⌊α * n⌋₊ : ℝ) ≤ α * n := Nat.floor_le (mul_nonneg h0 hnpos.le)
    have hk' : 1 / (n : ℝ) < β - α := by rw [hn]; push_cast; exact hk
    rw [div_lt_iff₀ hnpos]
    have : (1 : ℝ) < (β - α) * n := by
      rw [div_lt_iff₀ hnpos] at hk'
      linarith
    push_cast
    nlinarith

end CapsetPaper.Strassen

end
