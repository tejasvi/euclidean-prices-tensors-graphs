module

public import CapsetPaper.PartIII.Defs

/-!
# Section 9.6 ("Star patterns and Zhu's lower bounds"): definitions and statements

Definition 9.11, Lemma 9.12, Theorem 9.13 and Remark 9.14 of version 7. We use the labelling of
Section 9.2 (`Cbar q`: two distinct letters are non-adjacent exactly when they differ by `±n`,
`q = 2n+1`), strong powers (`strongPow`), `α = SimpleGraph.indepNum` and `Θ = shannonCapacity`, all
from `CapsetPaper.PartIII.Defs`.

* `Pattern q d`: a word in `(Z_q ∪ {∗})^d`, with `none` for a star; `stars P = J(P)`;
  `Compatible P Q` (Definition 9.11).
* `starCount F j`: the number `c_j` of members of a family `F` with exactly `j` stars.
* `Lemma_9_12`: both claims of Lemma 9.12, for every `q = 2n+1` (`n ≥ 1`) and `d`. The root claim
  also says that the positive root exists and is unique when some `c_j` with `j < d` is positive.
* `starFamily`: the 42 patterns of Table 7, in the labelling of the table.
* `Thm_9_13`: Theorem 9.13, with the certificate, the recursion, Zhu's value `65^{1/6}`, the
  comparison with it and the bracket of `r_9`.
* `Remark_9_14`: the mathematical claims of Remark 9.14.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

/-- A pattern of length `d` over `Z_q` (Definition 9.11): a word in `(Z_q ∪ {∗})^d`, where `none`
is a star. -/
abbrev Pattern (q d : ℕ) := Fin d → Option (ZMod q)

/-- The stars `J(P) = {i : P_i = ∗}` of a pattern. -/
def stars {q d : ℕ} (P : Pattern q d) : Finset (Fin d) := Finset.univ.filter (fun i => P i = none)

/-- **Definition 9.11** (label `sh:def:pattern`):

"Let $q=2n+1$. A \emph{pattern} of length $d$ is a word $P\in(\Z_q\cup\{\ast\})^d$; its
\emph{stars} are the positions $J(P)=\{i:P_i=\ast\}$. Two patterns $P,Q$ are \emph{compatible} if
some coordinate $i\notin J(P)\cup J(Q)$ has $P_i-Q_i=\pm n$, i.e.\ the two letters are distinct and
non-adjacent in $\Cb{q}$ (cube labelling)."

Formal reading: some coordinate `i` carries letters `a = P_i`, `b = Q_i` (no star) with
`a - b = ±n`, where `n = q / 2` (`half q`). -/
def Compatible {q d : ℕ} (P Q : Pattern q d) : Prop :=
  ∃ i : Fin d, ∃ a b : ZMod q, P i = some a ∧ Q i = some b ∧
    (a - b = ((half q : ℕ) : ZMod q) ∨ a - b = -((half q : ℕ) : ZMod q))

/-- `c_j`: the number of members of `F` with exactly `j` stars. -/
def starCount {q d : ℕ} (F : Finset (Pattern q d)) (j : ℕ) : ℕ :=
  (F.filter (fun P => (stars P).card = j)).card

/-- `a_m = α(C̄_q^{⊠m})`. -/
noncomputable def alphaPow (q m : ℕ) : ℕ := (strongPow (Cbar q) m).indepNum

/-- **Lemma 9.12** (label `sh:lem:pattern`):

"Let $\mathcal F$ be a family of pairwise compatible patterns of length $d$ over $\Z_q$, and let
$c_j$ be the number of members with exactly $j$ stars ($0\le j<d$). Then, with
$a_m=\alpha(\Cb{q}^{\boxtimes m})$, \[ a_{t+d}\ \ge\ \sum_{j=0}^{d-1}c_j\,a_{t+j}\qquad(t\ge0), \]
and $\Theta(\Cb{q})\ge r$, where $r$ is the unique positive root of $x^d=\sum_{j<d}c_jx^j$."

Formal reading: `q = 2n+1` with `n ≥ 1` (as the "i.e." of Definition 9.11 presumes) and every `d`;
the family is a `Finset` of patterns, pairwise compatible. The recursion holds for every `t`. If some
`c_j` (`j < d`) is positive, the equation has exactly one positive root. Every positive root `r`
satisfies `r ≤ Θ(C̄_q)`. (If all `c_j` with `j < d` vanish, there is no positive root and the last
claim is vacuous.) -/
def Lemma_9_12 : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → ∀ F : Finset (Pattern (2 * n + 1) d),
    (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Compatible P Q) →
    (∀ t : ℕ, ∑ j ∈ Finset.range d, starCount F j * alphaPow (2 * n + 1) (t + j) ≤
        alphaPow (2 * n + 1) (t + d)) ∧
    ((∃ j < d, 0 < starCount F j) →
      ∃! r : ℝ, 0 < r ∧ r ^ d = ∑ j ∈ Finset.range d, (starCount F j : ℝ) * r ^ j) ∧
    (∀ r : ℝ, 0 < r → r ^ d = ∑ j ∈ Finset.range d, (starCount F j : ℝ) * r ^ j →
      r ≤ shannonCapacity (Cbar (2 * n + 1)))

/-- The 42 patterns of Table 7, as lists of letters `0, …, 8`, with `9` for a star. Two letters are
non-adjacent in `C̄_9` exactly when they differ by `±4`. -/
def starTable : List (List ℕ) :=
  [[6,1,9,9,2,5], [5,1,9,9,6,6], [6,5,9,1,9,6], [9,6,2,5,9,9], [9,5,6,6,9,9], [2,4,3,1,2,3],
   [6,4,3,1,3,1], [2,8,4,1,2,3], [6,8,4,1,3,1], [4,3,7,2,3,1], [8,3,7,2,4,1], [4,7,8,1,3,1],
   [8,7,8,1,4,1], [2,1,2,5,2,3], [6,1,2,5,3,1], [4,1,6,6,3,1], [8,1,6,6,4,1], [1,2,2,3,6,4],
   [5,2,2,3,7,2], [1,6,3,1,6,4], [5,6,3,1,7,2], [3,1,6,4,7,2], [7,1,6,4,8,1], [3,5,7,2,7,2],
   [7,5,7,2,8,1], [1,2,1,7,6,4], [5,2,1,7,7,2], [3,1,5,8,7,2], [7,1,5,8,8,1], [2,4,3,1,1,7],
   [2,8,4,1,1,7], [2,3,7,2,2,5], [2,7,8,1,2,5], [2,1,2,5,1,7], [2,1,6,6,2,5], [1,2,2,3,5,8],
   [1,6,3,1,5,8], [1,1,6,4,6,6], [1,5,7,2,6,6], [1,2,1,7,5,8], [1,1,5,8,6,6], [0,0,0,0,0,0]]

/-- A row of `starTable` as a pattern in `(Z_9 ∪ {∗})^6`. -/
def toPattern (l : List ℕ) : Pattern 9 6 :=
  fun i => if l.getD i 9 < 9 then some ((l.getD i 9 : ℕ) : ZMod 9) else none

/-- The family of Table 7. -/
def starFamily : Finset (Pattern 9 6) := (starTable.map toPattern).toFinset

/-- **Theorem 9.13** (label `sh:thm:stars`, computer-assisted):

"$\Theta(\Cb{9})\ge r_9=2.00635180569938\ldots$, the positive root of $x^6=2x^3+3x^2+37$. This
improves Zhu's bound $65^{1/6}=2.00517\ldots$ [Zhu25] and the values reported on the tracker
(Remark~\ref{sh:rem:stars})."

Formal reading, with the claims of the proof: the 42 patterns of Table 7 are distinct and pairwise
compatible, with `(c_0, …, c_5) = (37, 0, 3, 2, 0, 0)`; `a_{t+6} ≥ 37 a_t + 3 a_{t+2} + 2 a_{t+3}`
for every `t`; the equation has exactly one positive root `r_9`; `2.00517 ≤ 65^{1/6} < 2.00518`;
and `Θ(C̄_9) ≥ r_9`, `r_9 > 65^{1/6}` and `2.006351805699389 < r_9 < 2.006351805699390` (which gives
the printed digits). The comparison with the values on the tracker is in `Remark_9_14`. -/
def Thm_9_13 : Prop :=
  starFamily.card = 42 ∧
  (∀ P ∈ starFamily, ∀ Q ∈ starFamily, P ≠ Q → Compatible P Q) ∧
  (starCount starFamily 0 = 37 ∧ starCount starFamily 1 = 0 ∧ starCount starFamily 2 = 3 ∧
    starCount starFamily 3 = 2 ∧ starCount starFamily 4 = 0 ∧ starCount starFamily 5 = 0) ∧
  (∀ t : ℕ, 37 * alphaPow 9 t + 3 * alphaPow 9 (t + 2) + 2 * alphaPow 9 (t + 3) ≤
    alphaPow 9 (t + 6)) ∧
  (∃! r : ℝ, 0 < r ∧ r ^ 6 = 2 * r ^ 3 + 3 * r ^ 2 + 37) ∧
  ((200517 / 10 ^ 5 : ℝ) ≤ (65 : ℝ) ^ ((1 : ℝ) / 6) ∧ (65 : ℝ) ^ ((1 : ℝ) / 6) < 200518 / 10 ^ 5) ∧
  ∀ r : ℝ, 0 < r → r ^ 6 = 2 * r ^ 3 + 3 * r ^ 2 + 37 →
    r ≤ shannonCapacity (Cbar 9) ∧ (65 : ℝ) ^ ((1 : ℝ) / 6) < r ∧
      (2006351805699389 / 10 ^ 15 : ℝ) < r ∧ r < 2006351805699390 / 10 ^ 15

/-- **Remark 9.14** (label `sh:rem:stars`), its mathematical claims:

"… the largest value listed there was the root $2.0056069304\ldots$ of $x^6=15x+35$.
Theorem~\ref{sh:thm:stars} exceeds it, and structurally so: $(2x^3+3x^2+37)-(15x+35)=
(x-2)(2x^2+7x-1)>0$ for $x>2$, so the family of Table~\ref{sh:tab:stars} beats every family of type
$(35,15)$; the margin is $r_9-2.0056069\ldots\approx7.4\cdot10^{-4}$, and
$r_9-65^{1/6}\approx1.2\cdot10^{-3}$."

Formal reading: `x^6 = 15x + 35` has exactly one positive root `ρ`; `2.0056069304 < ρ <
2.0056069305` (which gives the printed digits) and `ρ < r_9`; the identity, for every real `x`; the
positivity for `x > 2`; and the margins read as rounding to two significant digits:
`r_9 - ρ ∈ (7.35, 7.45)·10^{-4}` and `r_9 - 65^{1/6} ∈ (1.15, 1.25)·10^{-3}`. The report of the
tracker values and the account of how the family was found (including its remark that
`j 2^{j-1}` slightly undercounts `(x^j - 2^j)/(x - 2)` for `x > 2`) are not formalized. -/
def Remark_9_14 : Prop :=
  (∃! ρ : ℝ, 0 < ρ ∧ ρ ^ 6 = 15 * ρ + 35) ∧
  (∀ ρ : ℝ, 0 < ρ → ρ ^ 6 = 15 * ρ + 35 →
    (20056069304 / 10 ^ 10 : ℝ) < ρ ∧ ρ < 20056069305 / 10 ^ 10 ∧
    ∀ r : ℝ, 0 < r → r ^ 6 = 2 * r ^ 3 + 3 * r ^ 2 + 37 → ρ < r) ∧
  (∀ x : ℝ, (2 * x ^ 3 + 3 * x ^ 2 + 37) - (15 * x + 35) = (x - 2) * (2 * x ^ 2 + 7 * x - 1)) ∧
  (∀ x : ℝ, 2 < x → 15 * x + 35 < 2 * x ^ 3 + 3 * x ^ 2 + 37) ∧
  (∀ ρ r : ℝ, 0 < ρ → ρ ^ 6 = 15 * ρ + 35 → 0 < r → r ^ 6 = 2 * r ^ 3 + 3 * r ^ 2 + 37 →
    (735 / 10 ^ 6 : ℝ) < r - ρ ∧ r - ρ < 745 / 10 ^ 6 ∧
    (115 / 10 ^ 5 : ℝ) < r - (65 : ℝ) ^ ((1 : ℝ) / 6) ∧ r - (65 : ℝ) ^ ((1 : ℝ) / 6) < 125 / 10 ^ 5)

end CapsetPaper.Shannon
