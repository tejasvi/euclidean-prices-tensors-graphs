module

public import CapsetPaper.PartIII.Stars.ChainDefs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Section 9.6: Zhu's dimension, Theorems 9.16 and 9.17, Corollary 9.18 (statements)

* `zhuF n a`: Zhu's `f_n(a)`, the number of coordinates that descend from one coordinate of side
  `a`; `f_n(a) = 1` for `a ≥ n` and `f_n(a) = f_n(a+1) + f_n(2a)` for `1 ≤ a < n`.
* `zhuR n`: `r_n`, the number of partitions of `2(n-1)` into powers of two;
  `Fact_zhuF_one`: Zhu's `f_n(1) = r_n`.
* `Thm_9_16`, `Thm_9_17`, `Cor_9_18`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

/-- Zhu's `f_n(a)` (text before Theorem 9.17): `f_n(a) = 1` for `a ≥ n` and
`f_n(a) = f_n(a+1) + f_n(2a)` for `1 ≤ a < n`. (The value at `a = 0`, which the paper does not use,
is set to `0`.) -/
def zhuF (n : ℕ) (a : ℕ) : ℕ :=
  if n ≤ a then 1 else if a = 0 then 0 else zhuF n (a + 1) + zhuF n (2 * a)
termination_by n - a
decreasing_by all_goals omega

/-- `r_n`: the number of partitions of `2(n-1)` into powers of two (Section 9). -/
noncomputable def zhuR (n : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition (2 * (n - 1)) // ∀ i ∈ p.parts, ∃ e : ℕ, i = 2 ^ e}

/-- In-text claim (before Theorem 9.17): "Zhu's proof shows $f_n(1)=r_n$". -/
def Fact_zhuF_one : Prop := ∀ n : ℕ, 1 ≤ n → zhuF n 1 = zhuR n

/-- **Theorem 9.16** (label `sh:thm:c11c13`):

"$\Theta(\Cb{11})\ge2.00020282668503\ldots$, the positive root of $x^{10}=16x^3+897$, and
$\Theta(\Cb{13})\ge2.00000904197208\ldots$, the positive root of $x^{14}=128x^4+14337$. These improve
Zhu's bounds $1025^{1/10}=2.00019522\ldots$ and $16385^{1/14}=2.00000871\ldots$."

Formal reading, for `q = 11` and `q = 13`:
* the recursions of the proof (Lemma 9.12): `a_{t+10} ≥ 897 a_t + 16 a_{t+3}` and
  `a_{t+14} ≥ 14337 a_t + 128 a_{t+4}`;
* each equation has exactly one positive root;
* Zhu's values: `2.00019522 ≤ 1025^{1/10} < 2.00019523` and `2.00000871 ≤ 16385^{1/14} < 2.00000872`;
* for the positive root `r`: `r ≤ Θ`, its bracket to `10^{-14}` (which gives the printed digits),
  and `r` exceeds Zhu's value. -/
def Thm_9_16 : Prop :=
  (∀ t : ℕ, 897 * alphaPow 11 t + 16 * alphaPow 11 (t + 3) ≤ alphaPow 11 (t + 10)) ∧
  (∃! r : ℝ, 0 < r ∧ r ^ 10 = 16 * r ^ 3 + 897) ∧
  ((200019522 / 10 ^ 8 : ℝ) ≤ (1025 : ℝ) ^ ((1 : ℝ) / 10) ∧
    (1025 : ℝ) ^ ((1 : ℝ) / 10) < 200019523 / 10 ^ 8) ∧
  (∀ r : ℝ, 0 < r → r ^ 10 = 16 * r ^ 3 + 897 →
    r ≤ shannonCapacity (Cbar 11) ∧ (200020282668503 / 10 ^ 14 : ℝ) < r ∧
      r < 200020282668504 / 10 ^ 14 ∧ (1025 : ℝ) ^ ((1 : ℝ) / 10) < r) ∧
  (∀ t : ℕ, 14337 * alphaPow 13 t + 128 * alphaPow 13 (t + 4) ≤ alphaPow 13 (t + 14)) ∧
  (∃! r : ℝ, 0 < r ∧ r ^ 14 = 128 * r ^ 4 + 14337) ∧
  ((200000871 / 10 ^ 8 : ℝ) ≤ (16385 : ℝ) ^ ((1 : ℝ) / 14) ∧
    (16385 : ℝ) ^ ((1 : ℝ) / 14) < 200000872 / 10 ^ 8) ∧
  (∀ r : ℝ, 0 < r → r ^ 14 = 128 * r ^ 4 + 14337 →
    r ≤ shannonCapacity (Cbar 13) ∧ (200000904197208 / 10 ^ 14 : ℝ) < r ∧
      r < 200000904197209 / 10 ^ 14 ∧ (16385 : ℝ) ^ ((1 : ℝ) / 14) < r)

/-- **Theorem 9.17** (label `sh:thm:alln`):

"For every $n\ge5$, $\Theta(\Cb{2n+1})>(2^{r_n}+1)^{1/r_n}$. More precisely, with $m=f_n(8)$, the
capacity $\Theta(\Cb{2n+1})$ is at least the positive root of
$x^{r_n}=2^{r_n-4-m}x^m+2^{r_n}+1-2^{r_n-4}$."

Formal reading, for every `n ≥ 5`, with `r = r_n` and `m = f_n(8)`:
* the strict inequality;
* the recursion of the proof (Lemma 9.12): `a_{t+r} ≥ (2^r + 1 - 2^{r-4}) a_t + 2^{r-4-m} a_{t+m}`;
* the equation has exactly one positive root, which is at most `Θ` and exceeds Zhu's value.

The exponents are natural numbers, with `r - 4 - m ≥ 0`. -/
def Thm_9_17 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    ((2 : ℝ) ^ zhuR n + 1) ^ ((1 : ℝ) / zhuR n) < shannonCapacity (Cbar (2 * n + 1)) ∧
    4 + zhuF n 8 ≤ zhuR n ∧
    (∀ t : ℕ, (2 ^ zhuR n + 1 - 2 ^ (zhuR n - 4)) * alphaPow (2 * n + 1) t +
        2 ^ (zhuR n - 4 - zhuF n 8) * alphaPow (2 * n + 1) (t + zhuF n 8) ≤
      alphaPow (2 * n + 1) (t + zhuR n)) ∧
    (∃! r : ℝ, 0 < r ∧ r ^ zhuR n = (2 : ℝ) ^ (zhuR n - 4 - zhuF n 8) * r ^ zhuF n 8 +
      ((2 : ℝ) ^ zhuR n + 1 - 2 ^ (zhuR n - 4))) ∧
    ∀ r : ℝ, 0 < r → r ^ zhuR n = (2 : ℝ) ^ (zhuR n - 4 - zhuF n 8) * r ^ zhuF n 8 +
      ((2 : ℝ) ^ zhuR n + 1 - 2 ^ (zhuR n - 4)) →
      r ≤ shannonCapacity (Cbar (2 * n + 1)) ∧ ((2 : ℝ) ^ zhuR n + 1) ^ ((1 : ℝ) / zhuR n) < r

/-- **Corollary 9.18** (label `sh:cor:zhustrict`):

"Zhu's bound $(2^{r_n}+1)^{1/r_n}$ equals $\Theta(\Cb{2n+1})$ for $n\le2$ and is strict for every
$n\ge3$."

Formal reading: `n ≥ 1` in the first claim (`q = 2n+1 ≥ 3`). -/
def Cor_9_18 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 2 →
    shannonCapacity (Cbar (2 * n + 1)) = ((2 : ℝ) ^ zhuR n + 1) ^ ((1 : ℝ) / zhuR n)) ∧
  ∀ n : ℕ, 3 ≤ n → ((2 : ℝ) ^ zhuR n + 1) ^ ((1 : ℝ) / zhuR n) < shannonCapacity (Cbar (2 * n + 1))

end CapsetPaper.Shannon
