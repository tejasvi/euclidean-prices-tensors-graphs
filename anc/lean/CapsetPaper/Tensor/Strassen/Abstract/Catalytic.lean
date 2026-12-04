module

public import CapsetPaper.Tensor.Strassen.Abstract.Basic

/-!
# Catalysts and weights

For a compatible preorder `P` with `0 ≤ x` and natural upper bounds:

* `Cat P x y := ∃ z, x + z ≤ y + z` (the catalytic relation) is again a compatible preorder;
* catalyst removal: `x + z ≤ y + z → k x + z ≤ k y + z`;
* `pow_le_of_cat`: `x ≤_cat V` (`V ∈ ℕ`) gives `x^j ≤ k (V + 1)^j` for all `j`;
* `weighted_bound`: `w u + Z ≤ w M + Z` with `1 ≤ w ≤ B` gives, for every `n`,
  `u^{n j} ≤ k_n (B M^n + 1)^j` for all `j`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CapsetPaper.Strassen

universe v

variable {S : Type v} [CommSemiring S]

/-- The **catalytic relation** of `P`: `x + z ≤ y + z` for some catalyst `z`. -/
def Cat (P : S → S → Prop) (x y : S) : Prop := ∃ z, P (x + z) (y + z)

theorem cat_congr {P : S → S → Prop} {x y x' y' : S} (h : Cat P x y) (hx : x = x')
    (hy : y = y') : Cat P x' y' :=
  hx ▸ hy ▸ h

namespace IsCompat

variable {P : S → S → Prop} (hP : IsCompat P)
include hP

theorem cat_of_le {x y : S} (h : P x y) : Cat P x y := ⟨0, by simpa using h⟩

theorem cat_trans {x y z : S} (h₁ : Cat P x y) (h₂ : Cat P y z) : Cat P x z := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  refine ⟨u + v, ?_⟩
  have a1 := hP.add_right _ _ v hu
  have a2 := hP.add_right _ _ u hv
  exact hP.congr (hP.trans' a1 a2 (by ring)) (by ring) (by ring)

theorem cat_mul_right {x y : S} (w : S) (h : Cat P x y) : Cat P (x * w) (y * w) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u * w, hP.congr (hP.mul_right _ _ w hu) (by ring) (by ring)⟩

theorem cat_mul_left {x y : S} (w : S) (h : Cat P x y) : Cat P (w * x) (w * y) :=
  cat_congr (hP.cat_mul_right w h) (mul_comm _ _) (mul_comm _ _)

/-- Catalyst removal: `x + z ≤ y + z` implies `k x + z ≤ k y + z` for every `k ∈ ℕ`. -/
theorem cat_natMul {x y z : S} (h : P (x + z) (y + z)) (k : ℕ) :
    P ((k : S) * x + z) ((k : S) * y + z) := by
  induction k with
  | zero => simpa using hP.refl z
  | succ k ih =>
    have a1 := hP.add_left x ih
    have a2 := hP.add_left ((k : S) * y) h
    push_cast
    exact hP.congr (hP.trans' a1 a2 (by ring)) (by ring) (by ring)

/-- `w u ≤_cat w v` implies `w u^n ≤_cat w v^n`. -/
theorem cat_weighted_pow {w u v : S} (h : Cat P (w * u) (w * v)) (n : ℕ) :
    Cat P (w * u ^ n) (w * v ^ n) := by
  induction n with
  | zero => exact hP.cat_of_le (by simpa using hP.refl w)
  | succ n ih =>
    have a1 := hP.cat_mul_right u ih
    have a2 := hP.cat_mul_left (v ^ n) h
    exact cat_congr (hP.cat_trans a1 (cat_congr a2 (by ring) rfl)) (by ring) (by ring)

/-- From `x ≤_cat V` with `V ∈ ℕ`: some natural `k ≥ 1` has `x^j ≤ k (V + 1)^j` for all `j`. -/
theorem pow_le_of_cat (hnn : ∀ x, P 0 x) (hle : ∀ x, ∃ n : ℕ, P x n) {x : S} {V : ℕ}
    (h : Cat P x (V : S)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ j : ℕ, P (x ^ j) ((k : S) * ((V : S) + 1) ^ j) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨C, hC⟩ := hle z
  refine ⟨C + 1, Nat.le_add_left 1 C, ?_⟩
  have h1 := hP.cat_natMul hz (C + 1)
  have h2 : P (((C + 1 : ℕ) : S) * x) (((C + 1 : ℕ) : S) * x + z) :=
    hP.le_add_of_nonneg hnn _ _
  have h3 : P (((C + 1 : ℕ) : S) * V + z) (((C + 1 : ℕ) : S) * V + C) := hP.add_left _ hC
  have h4 : P (((C + 1 : ℕ) : S) * V + (C : S)) (((C + 1 : ℕ) : S) * ((V : S) + 1)) := by
    have : P (C : S) ((C + 1 : ℕ) : S) := hP.nat_mono hnn (Nat.le_succ C)
    exact hP.congr (hP.add_left (((C + 1 : ℕ) : S) * V) this) rfl (by push_cast; ring)
  have hkx : P (((C + 1 : ℕ) : S) * x) (((C + 1 : ℕ) : S) * ((V : S) + 1)) :=
    hP.trans _ _ _ h2 (hP.trans _ _ _ h1 (hP.trans _ _ _ h3 h4))
  have hpow : ∀ j : ℕ, P (((C + 1 : ℕ) : S) * x ^ j) (((C + 1 : ℕ) : S) * ((V : S) + 1) ^ j) := by
    intro j
    induction j with
    | zero => simpa using hP.refl _
    | succ j ih =>
      have a1 := hP.mul_right _ _ x ih
      have a2 := hP.mul_left (((V : S) + 1) ^ j) hkx
      exact hP.congr (hP.trans' a1 a2 (by ring)) (by ring) (by ring)
  intro j
  have h1k : P (1 : S) ((C + 1 : ℕ) : S) := by
    simpa using hP.nat_mono hnn (show 1 ≤ C + 1 by omega)
  have := hP.mul_right _ _ (x ^ j) h1k
  exact hP.trans _ _ _ (hP.congr this (one_mul _) rfl) (hpow j)

/-- **Weighted catalytic bound.**  If `w u + Z ≤ w M + Z` with `1 ≤ w ≤ B` (`M, B ∈ ℕ`), then for
every `n` some natural `k ≥ 1` has `u^{n j} ≤ k (B M^n + 1)^j` for all `j`. -/
theorem weighted_bound (hnn : ∀ x, P 0 x) (hle : ∀ x, ∃ n : ℕ, P x n) {w u Z : S} {M B : ℕ}
    (h : P (w * u + Z) (w * M + Z)) (hw : P 1 w) (hB : P w B) (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧
      ∀ j : ℕ, P (u ^ (n * j)) ((k : S) * (((B * M ^ n : ℕ) : S) + 1) ^ j) := by
  have hcat : Cat P (w * u) (w * M) := ⟨Z, h⟩
  have h1 := hP.cat_weighted_pow hcat n
  have h2 : P (u ^ n) (w * u ^ n) := hP.congr (hP.mul_right _ _ (u ^ n) hw) (one_mul _) rfl
  have h3 : P (w * (M : S) ^ n) ((B * M ^ n : ℕ) : S) := by
    push_cast
    exact hP.mul_right _ _ _ hB
  have h4 : Cat P (u ^ n) ((B * M ^ n : ℕ) : S) :=
    hP.cat_trans (hP.cat_of_le h2) (hP.cat_trans h1 (hP.cat_of_le h3))
  obtain ⟨k, hk, hj⟩ := hP.pow_le_of_cat hnn hle h4
  exact ⟨k, hk, fun j => by rw [pow_mul]; exact hj j⟩

end IsCompat

end CapsetPaper.Strassen

end
