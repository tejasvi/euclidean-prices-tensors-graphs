module

public import CapsetPaper.PartIII.Defs
public import CapsetPaper.PartIII.CountMatrix
public import CapsetPaper.CompHyp.Search4D
public import CapsetPaper.CompHyp.B45

/-!
# Part III (Section 9 and Main Theorem D): statements

One `def … : Prop` per result of Section 9 ("Odd-cycle complements in the Shannon spectrum") and
for Main Theorem D, with the printed number and the paper's statement verbatim in the docstring
(source: the paper, version 2; printed numbers of version 2, which in Part III are those of
version 1).  Proofs come later as `theorem … : <Name>` in separate files.

Conventions (see `CapsetPaper.PartIII.Defs`):
* `Cbar q` is the paper's `C̄_q` in the paper's labeling (`C_q` = Cayley graph of `Z_q` with
  connection set `{±n}`, `q = 2n+1`); `strongPow G d` is `G^{⊠d}`; `α = SimpleGraph.indepNum`;
  `shannonCapacity` is `Θ(G) = sup_{d ≥ 1} α(G^{⊠d})^{1/d}`; `α_d = α(C̄_q^{⊠d})`.
* Standing convention of Section 9: "This section concerns the complements `C̄_q` of the odd cycles
  `C_q`, `q = 2n+1 ≥ 7`."  Statements about a general `q` are therefore stated for `q = 2n+1` with
  `n ≥ 3`; this restriction is the paper's convention, flagged in each docstring.
* Results the paper proves by computation take the computational hypothesis as a premise:
  `Search4D` (`CapsetPaper.CompHyp.Search4D`) for the `q = 7, 9` cases of Theorem 9.2, and
  `B45Unsat` (`CapsetPaper.CompHyp.B45`) for Theorem 9.3 and the "only if" of Corollary 9.4.
  Unconditional parts are split off as separate statements.

Not formalized as statements: Section 10.3 (open problems), and the informal comparison sentences
of Section 9.1 (Lovász bound, Zhu's growth rate `r_n`).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-! ## Main Theorem D (Section 1.4) -/

/-- **Main Theorem D** (printed "Theorem D", label `thm:E`, Section 1.4):

"$\alpha(\overline{C}_7^{\boxtimes5})\ge35$. Consequently
$\Theta(\overline{C}_7)\ge35^{1/5}=2.0361\ldots$."

Here `\overline{C}_7` is the complement of the usual 7-cycle, `(SimpleGraph.cycleGraph 7)ᶜ` on
`Fin 7` (Section 1.4 precedes the labeling of Section 9.2; `Thm_9_1` is the same statement in the
labeling of Section 9, `Cbar 7`, and the two are linked by `Fact_Cq_labeling`).  The decimal
expansion "`= 2.0361…`" is included as `2.0361 ≤ 35^{1/5} < 2.0362`. -/
def MainThm_D : Prop :=
  35 ≤ (strongPow (SimpleGraph.cycleGraph 7)ᶜ 5).indepNum ∧
  (35 : ℝ) ^ ((1 : ℝ) / 5) ≤ shannonCapacity (SimpleGraph.cycleGraph 7)ᶜ ∧
  ((2.0361 : ℝ) ≤ (35 : ℝ) ^ ((1 : ℝ) / 5) ∧ (35 : ℝ) ^ ((1 : ℝ) / 5) < 2.0362)

/-! ## Section 9.1: results -/

/-- **Theorem 9.1** (label `sh:thm:record`):

"$\alpha(\Cb{7}^{\boxtimes5})\ge35$. Consequently $\Theta(\Cb{7})\ge35^{1/5}=2.03616\ldots$, which
improves the bound $17^{1/4}=2.03054\ldots$ of Bohman and Holzman."

Formal reading: `α(C̄₇^{⊠5}) ≥ 35`; `Θ(C̄₇) ≥ 35^{1/5}`; the decimal expansions
`2.03616 ≤ 35^{1/5} < 2.03617` and `2.03054 ≤ 17^{1/4} < 2.03055`; and "improves":
`17^{1/4} < 35^{1/5}`.  (That `17^{1/4}` is a lower bound for `Θ(C̄₇)`, due to Bohman and
Holzman, is cited, not claimed; it also follows from Theorem 9.2.) -/
def Thm_9_1 : Prop :=
  35 ≤ (strongPow (Cbar 7) 5).indepNum ∧
  (35 : ℝ) ^ ((1 : ℝ) / 5) ≤ shannonCapacity (Cbar 7) ∧
  ((2.03616 : ℝ) ≤ (35 : ℝ) ^ ((1 : ℝ) / 5) ∧ (35 : ℝ) ^ ((1 : ℝ) / 5) < 2.03617) ∧
  ((2.03054 : ℝ) ≤ (17 : ℝ) ^ ((1 : ℝ) / 4) ∧ (17 : ℝ) ^ ((1 : ℝ) / 4) < 2.03055) ∧
  (17 : ℝ) ^ ((1 : ℝ) / 4) < (35 : ℝ) ^ ((1 : ℝ) / 5)

/-- **Theorem 9.2** (label `sh:thm:4d`; "computer-assisted for $q\in\{7,9\}$"):

"$\alpha(\Cb{7}^{\boxtimes4})=17$, and $\alpha(\Cb{2n+1}^{\boxtimes4})=16$ for every $n\ge4$."

The paper proves the upper bounds for `q = 7` and `q = 9` (`n = 3, 4`) by the computation of
Section 9.4, so the full statement takes `Search4D` as a premise.  Unconditional parts:
`Thm_9_2_lower` (both lower bounds) and `Prop_9_7` (`n ≥ 5`); the two computational cases
separately: `Thm_9_2_q7`, `Thm_9_2_q9`. -/
def Thm_9_2 : Prop :=
  Search4D →
    (strongPow (Cbar 7) 4).indepNum = 17 ∧
    ∀ n : ℕ, 4 ≤ n → (strongPow (Cbar (2 * n + 1)) 4).indepNum = 16

/-- **Theorem 9.2, lower bounds** (unconditional part of Theorem 9.2): `α(C̄₇^{⊠4}) ≥ 17` and
`α(C̄_{2n+1}^{⊠4}) ≥ 16` for every `n ≥ 4`.  (Paper, Section 9.4: "the explicit set of size `17` of
Bohman and Holzman (an alternative one is in the ancillary files), the product set of size
`16`".) -/
def Thm_9_2_lower : Prop :=
  17 ≤ (strongPow (Cbar 7) 4).indepNum ∧
  ∀ n : ℕ, 4 ≤ n → 16 ≤ (strongPow (Cbar (2 * n + 1)) 4).indepNum

/-- **Theorem 9.2, case `q = 7`** (computational): under `Search4D_q7`,
`α(C̄₇^{⊠4}) = 17`.  (Section 9.4: "We prove that $\Cb{7}^{\boxtimes4}$ has no independent set of
size $N=18$".) -/
def Thm_9_2_q7 : Prop := Search4D_q7 → (strongPow (Cbar 7) 4).indepNum = 17

/-- **Theorem 9.2, case `q = 9`** (computational): under `Search4D_q9`,
`α(C̄₉^{⊠4}) = 16`.  (Section 9.4: "… and that $\Cb{9}^{\boxtimes4}$ has none of size
$N=17$".) -/
def Thm_9_2_q9 : Prop := Search4D_q9 → (strongPow (Cbar 9) 4).indepNum = 16

/-- **Theorem 9.3** (label `sh:thm:orthant`; "computer-assisted"):

"$\Cb{9}^{\boxtimes5}$ has no independent set of size $33$ of orthant type. Equivalently, Zhu's box
$B(4,4,4,4,4)$ is not good (Subsection~\ref{sh:subsec:boxes})."

Takes `B45Unsat` as a premise (the paper's proof rests on the 71 unsatisfiable formulas).  The
equivalence of the two formulations is unconditional and stated separately as `Thm_9_3_equiv`.
`IsOrthantType` includes independence. -/
def Thm_9_3 : Prop :=
  B45Unsat →
    (¬ ∃ P : Finset (Fin 5 → ZMod 9), P.card = 33 ∧ IsOrthantType 9 5 P) ∧
    ¬ IsGoodBox (cubeSides 4 5)

/-- **Theorem 9.3, the equivalence** (unconditional part of Theorem 9.3): `C̄₉^{⊠5}` has an
independent set of size `33` of orthant type iff `B(4,4,4,4,4)` is good. -/
def Thm_9_3_equiv : Prop :=
  (∃ P : Finset (Fin 5 → ZMod 9), P.card = 33 ∧ IsOrthantType 9 5 P) ↔ IsGoodBox (cubeSides 4 5)

/-- **Corollary 9.4** (label `sh:cor:zhu`):

"The box $B(4^k)$ is good if and only if $k\ge6$. In particular, six dimensions are optimal for
Zhu's method on $\Cb{9}$."

Takes `B45Unsat` as a premise (the "only if" uses Theorem 9.3).  The "if" direction is
unconditional and stated separately as `Cor_9_4_if` (from Zhu's good box `B(4^6)`, a finite
fact to be proved, and Lemma 9.10).

Formal reading of "In particular": Zhu's method on `C̄₉` produces exactly the orthant-type
independent sets of size `2^k + 1` in `C̄₉^{⊠k}` (Section 9.5: "They are the sets that Zhu's proof
… builds from a skeleton of `B(n^k)`"), so the second conjunct says that these exist iff `k ≥ 6`.
The third conjunct makes "optimal" literal: among the dimensions `k ≥ 6` where the method
applies, the resulting bound `(2^k + 1)^{1/k}` on `Θ(C̄₉)` is largest at `k = 6`, namely
`65^{1/6}`. -/
def Cor_9_4 : Prop :=
  B45Unsat →
    (∀ k : ℕ, IsGoodBox (cubeSides 4 k) ↔ 6 ≤ k) ∧
    (∀ k : ℕ, (∃ P : Finset (Fin k → ZMod 9), P.card = 2 ^ k + 1 ∧ IsOrthantType 9 k P) ↔ 6 ≤ k) ∧
    (∀ k : ℕ, 6 ≤ k → ((2 : ℝ) ^ k + 1) ^ ((1 : ℝ) / k) ≤ (65 : ℝ) ^ ((1 : ℝ) / 6))

/-- **Corollary 9.4, "if"** (unconditional part of Corollary 9.4): `B(4^k)` is good for every
`k ≥ 6`.  (Proof in the paper: "Zhu shows that $B(4^6)$ is good, and Lemma~\ref{sh:lem:mono}
extends this to every $k\ge6$.") -/
def Cor_9_4_if : Prop := ∀ k : ℕ, 6 ≤ k → IsGoodBox (cubeSides 4 k)

/-! ## Section 9.2: conventions and two elementary bounds -/

/-- **Lemma 9.5** (label `sh:lem:window`; "window bound"):

"Let $P$ be independent in $\Cb{q}^{\boxtimes d}$, and let $W_1,\dots,W_m$ be windows in $m$
distinct coordinates $i_1,\dots,i_m$. Then at most $\alpha_{d-m}$ points $x\in P$ satisfy
$x_{i_l}\in W_l$ for all $l$. In particular the profile of $P$ in each coordinate has all window
sums at most $\alpha_{d-1}$, and $\alpha_d\le\lfloor\alpha_{d-1}q/n\rfloor$."

Formalization: `q = 2n+1` with `n ≥ 3` (the standing convention `q ≥ 7` of Section 9); the
coordinates `i_1, …, i_m` are an injective `i : Fin m → Fin d`; `α_e = α(C̄_q^{⊠e})`; the last
claim (which does not involve `P`) is stated for `d ≥ 1`, with `⌊·⌋` as natural-number
division. -/
def Lemma_9_5 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : ℕ,
    (∀ P : Finset (Fin d → ZMod (2 * n + 1)),
      (strongPow (Cbar (2 * n + 1)) d).IsIndepSet (P : Set (Fin d → ZMod (2 * n + 1))) →
      (∀ (m : ℕ) (i : Fin m → Fin d) (W : Fin m → Finset (ZMod (2 * n + 1))),
          Function.Injective i → (∀ l, IsWindow (2 * n + 1) (W l)) →
          (P.filter fun x => ∀ l, x (i l) ∈ W l).card ≤
            (strongPow (Cbar (2 * n + 1)) (d - m)).indepNum) ∧
      (∀ (i : Fin d) (W : Finset (ZMod (2 * n + 1))), IsWindow (2 * n + 1) W →
          ∑ j ∈ W, profile P i j ≤ (strongPow (Cbar (2 * n + 1)) (d - 1)).indepNum)) ∧
    (1 ≤ d → (strongPow (Cbar (2 * n + 1)) d).indepNum ≤
      (strongPow (Cbar (2 * n + 1)) (d - 1)).indepNum * (2 * n + 1) / n)

/-- **Lemma 9.6** (label `sh:lem:paircount`; "pair count"):

"If $P$ is independent in $\Cb{q}^{\boxtimes d}$, then
$\sum_{i=1}^dF_i(P)\ge\binom{|P|}{2}$."

`F_i(P)` is `sepPairs P i`, the number of 2-element subsets of `P` separated by coordinate `i`.
Stated for `q = 2n+1`, `n ≥ 3` (standing convention of Section 9). -/
def Lemma_9_6 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : ℕ, ∀ P : Finset (Fin d → ZMod (2 * n + 1)),
    (strongPow (Cbar (2 * n + 1)) d).IsIndepSet (P : Set (Fin d → ZMod (2 * n + 1))) →
    P.card.choose 2 ≤ ∑ i : Fin d, sepPairs P i

/-- **Proposition 9.7** (label `sh:prop:counting`):

"$\alpha(\Cb{2n+1}^{\boxtimes4})=16$ for every $n\ge5$." -/
def Prop_9_7 : Prop := ∀ n : ℕ, 5 ≤ n → (strongPow (Cbar (2 * n + 1)) 4).indepNum = 16

/-- **In-text fact of Section 9.2** (required by the plan): "The remaining value
$\alpha(\Cb{7}^{\boxtimes3})=8$ follows from an exhaustive search: the vertex-transitive graph
$\Cb{7}^{\boxtimes3}$ has no independent set of size $9$ containing $0$."  The statement is
`α(C̄₇^{⊠3}) = 8` (to be proved in Lean, not assumed). -/
def Fact_alpha_C7_cube : Prop := (strongPow (Cbar 7) 3).indepNum = 8

/-! ## Section 9.3: the record for `C̄₇` -/

/-- **Remark 9.8** (the facts it asserts):

"Each coset of $C$ is itself independent, because $C$ is a \emph{separating} code: every nonzero
codeword has an entry $\pm3$. Equivalently, every nonzero codeword has entries in all three
classes $\{\pm1\},\{\pm2\},\{\pm3\}$, since multiplication by $2$ permutes these classes
cyclically. Unions of cosets of separating codes are close in spirit to the subgroup and lattice
constructions of Buys, Polak and Zuiddam for fraction graphs~\cite{sh:BuysPolakZuiddam25}, of which
$\Cb{7}$ is the case $7/3$."

Formalized facts (the last sentence is a comparison with the literature and is not formalized):
1. every coset `v + C` is independent in `C̄₇^{⊠5}`;
2. `C` is separating: every nonzero codeword has an entry `±3`;
3. "equivalently": for every code `C' ≤ Z_7^5` (additive subgroup), "every nonzero codeword has
   an entry `±3`" holds iff "every nonzero codeword has entries in each of the classes `{±1}`,
   `{±2}`, `{±3}`" (the paper's reason, multiplication by `2` permuting the classes, applies to
   every such code, since `C'` is closed under `x ↦ 2x` and `x ↦ 4x`);
4. multiplication by `2` maps `{±1} → {±2} → {±3} → {±1}`.
`C = CRec` is the subgroup generated by `g = (3,2,2,1,1)` (see `CRec`). -/
def Remark_9_8 : Prop :=
  (∀ v : Fin 5 → ZMod 7,
    (strongPow (Cbar 7) 5).IsIndepSet ((fun c => v + c) '' (CRec : Set (Fin 5 → ZMod 7)))) ∧
  (∀ c ∈ CRec, c ≠ 0 → ∃ i, c i = 3 ∨ c i = -3) ∧
  (∀ C' : AddSubgroup (Fin 5 → ZMod 7),
    (∀ c ∈ C', c ≠ 0 → ∃ i, c i = 3 ∨ c i = -3) ↔
      (∀ c ∈ C', c ≠ 0 →
        (∃ i, c i = 1 ∨ c i = -1) ∧ (∃ i, c i = 2 ∨ c i = -2) ∧ (∃ i, c i = 3 ∨ c i = -3))) ∧
  (({1, -1} : Finset (ZMod 7)).image (2 * ·) = {2, -2} ∧
   ({2, -2} : Finset (ZMod 7)).image (2 * ·) = {3, -3} ∧
   ({3, -3} : Finset (ZMod 7)).image (2 * ·) = {1, -1})

/-! ## Section 9.5: Zhu's boxes -/

/-- **Lemma 9.10** (label `sh:lem:mono`):

"If $B(n^k)$ is good, then so is $B(n^{k+1})$."

Stated for `n ≥ 3` (standing convention `q = 2n+1 ≥ 7` of Section 9; the paper's proof via
(i), (ii) works for every `n ≥ 1`, and for `n = 0` the box is empty) and every `k`. -/
def Lemma_9_10 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → IsGoodBox (cubeSides n k) → IsGoodBox (cubeSides n (k + 1))

/-! ## Further in-text facts of Section 9 (not numbered; used by the proofs) -/

/-- In-text fact (Section 9.2): "Multiplication by $n$ maps $\{\pm1\}$ onto $\{\pm n\}$ in $\Z_q$,
so $C_q$ is the Cayley graph of $\Z_q$ with connection set $\{\pm n\}$."  Formal: the standard
cycle `cycleGraph q` (Mathlib, connection set `{±1}`) is isomorphic to `Cq q` for `q = 2n+1`,
`n ≥ 1`; this justifies the labeling used throughout. -/
def Fact_Cq_labeling : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nonempty (SimpleGraph.cycleGraph (2 * n + 1) ≃g Cq (2 * n + 1))

/-- In-text fact (Section 9.2): "A set $P\subseteq\Z_q^d$ is independent in
$\Cb{q}^{\boxtimes d}$ exactly when every two distinct points of $P$ are separated by some
coordinate."  (`q = 2n+1`, `n ≥ 3`.) -/
def Fact_indep_iff_separated : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : ℕ, ∀ P : Set (Fin d → ZMod (2 * n + 1)),
    (strongPow (Cbar (2 * n + 1)) d).IsIndepSet P ↔
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ i, Separates i x y

/-- In-text fact (Section 9.2): "We use $\alpha_1=2$, $\alpha_2=4$ and $\alpha_3=8$ for all
$q\ge7$."  (`α_d = α(C̄_q^{⊠d})`.)  The paper derives the upper bounds from the Lovász number
for `q ≥ 9`; the Lean proof uses an elementary route instead, without `ϑ`: `α_1 = 2` directly;
`α_2 ≤ ⌊2q/n⌋ = 4` for `n ≥ 3` and `α_3 ≤ ⌊4q/n⌋ = 8` for `n ≥ 5`, by Lemma 9.5; for `n = 4`
(`q = 9`), a 9-point independent set in `C̄₉^{⊠3}` would have every profile entry `≥ 9 - 2·4 = 1`
(the complement of a residue is two windows) and `≤ 4 - 3·1 = 1` (a window through the residue has
3 further entries), so `F_i = 9` and `∑ F_i = 27 < 36 = C(9,2)`, contradicting Lemma 9.6; for
`n = 3` (`q = 7`), `Fact_alpha_C7_cube`. -/
def Fact_alpha_small : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (strongPow (Cbar (2 * n + 1)) 1).indepNum = 2 ∧
    (strongPow (Cbar (2 * n + 1)) 2).indepNum = 4 ∧
    (strongPow (Cbar (2 * n + 1)) 3).indepNum = 8

/-- In-text fact (Section 9.2): "In terms of the profile, $F_i(P)=\sum_{j\in\Z_q}a_ja_{j+n}$."
(`q = 2n+1`, `n ≥ 3`.) -/
def Fact_F_profile : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : ℕ, ∀ P : Finset (Fin d → ZMod (2 * n + 1)), ∀ i : Fin d,
    sepPairs P i = ∑ j : ZMod (2 * n + 1), profile P i j * profile P i (j + (n : ZMod (2 * n + 1)))

/-- In-text consequence (Section 9.1): "the standard bound
$\alpha(G^{\boxtimes(d+1)})\le\alpha(G^{\boxtimes d})\,q/n$ (Lemma~\ref{sh:lem:window}) gives
$\alpha(\Cb{7}^{\boxtimes5})\le39$ and $\alpha(\Cb{9}^{\boxtimes5})\le36$."  It uses Theorem 9.2,
hence `Search4D`. -/
def Fact_fifth_power_upper : Prop :=
  Search4D → (strongPow (Cbar 7) 5).indepNum ≤ 39 ∧ (strongPow (Cbar 9) 5).indepNum ≤ 36

/-- In-text fact (proof of Theorem 9.1): `P = R + C` has `35` elements and is independent in
`C̄₇^{⊠5}` (Table 6). -/
def Fact_PRec : Prop :=
  PRec.ncard = 35 ∧ (strongPow (Cbar 7) 5).IsIndepSet PRec

/-- In-text fact (Section 9.5): "Hence the set is independent if and only if (i) every $\mu_c$ has
an entry equal to $n$ …, and (ii) for all $c\ne d$ there is a coordinate $i$ with $c_i\ne d_i$ and
$\mu_{c,i}+\mu_{d,i}\in\{n,n+1\}$", for the set `{0} ∪ {x_c}` with `x_{c,i} = μ_{c,i}` when
`c_i = 0` and `x_{c,i} = -μ_{c,i}` when `c_i = 1`, `μ_{c,i} ∈ {1, …, n}`.  (`q = 2n+1`,
`n ≥ 3`, `k ≥ 1`: for `k = 0` the only `x_c` is the empty vector `0`, so the set is `{0}`, which is
independent while (i) fails; the paper's "(i) … so `x_c` is separated from `0`" presupposes
`x_c ≠ 0`, i.e. `k ≥ 1`.) -/
def Fact_orthant_iff_mu : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → ∀ μ : (Fin k → Fin 2) → Fin k → ℕ, (∀ c i, 1 ≤ μ c i ∧ μ c i ≤ n) →
    ((strongPow (Cbar (2 * n + 1)) k).IsIndepSet
        ({0} ∪ Set.range (fun c : Fin k → Fin 2 => fun i : Fin k =>
          if c i = 0 then ((μ c i : ℕ) : ZMod (2 * n + 1)) else -((μ c i : ℕ) : ZMod (2 * n + 1))))
      ↔ ZhuMu n k μ)

/-- In-text fact (Section 9.5): "Thus orthant-type sets of size $2^k+1$ correspond to skeletons of
$B(n^k)$, so they exist exactly when $B(n^k)$ is good."  (`q = 2n+1`, `n ≥ 3`, every `k`.) -/
def Fact_orthant_iff_good : Prop :=
  ∀ n k : ℕ, 3 ≤ n →
    ((∃ P : Finset (Fin k → ZMod (2 * n + 1)), P.card = 2 ^ k + 1 ∧ IsOrthantType (2 * n + 1) k P)
      ↔ IsGoodBox (cubeSides n k))

/-- A profile is *admissible* for `N` points (Step 1 of Section 9.4): it sums to `N` and has all
window sums at most `α_3 = 8`. -/
def IsAdmissibleProfile (q N : ℕ) [NeZero q] (a : ZMod q → ℕ) : Prop :=
  ∑ j, a j = N ∧ ∀ t : ZMod q, ∑ j ∈ window q t, a j ≤ 8

/-- In-text fact (Section 9.4, Step 1), with the representatives of the programs: "For $q=7$,
$N=18$ there are $28$ such profiles. Up to the dihedral group of $\Z_7$ they form $4$ classes,
with representatives $(2,2,2,4,2,2,4)$, $(2,2,3,3,2,2,4)$, $(2,2,3,3,2,3,3)$ and
$(2,3,2,3,2,3,3)$."  Formal: the representatives `reps7` are admissible, pairwise in different
dihedral classes, and every admissible profile is the composite of one of them with a dihedral
map.  (The count `28` is not included.) -/
def Fact_step1_q7 : Prop :=
  (∀ i : Fin reps7.length, IsAdmissibleProfile 7 18 (profileOfList 7 (reps7.get i))) ∧
  (∀ (i j : Fin reps7.length) (f : Bool) (r : ZMod 7),
    profileOfList 7 (reps7.get i) = profileOfList 7 (reps7.get j) ∘ dihedral f r → i = j) ∧
  (∀ a : ZMod 7 → ℕ, IsAdmissibleProfile 7 18 a →
    ∃ (i : Fin reps7.length) (f : Bool) (r : ZMod 7),
      a = profileOfList 7 (reps7.get i) ∘ dihedral f r)

/-- In-text fact (Section 9.4, Step 1), with the representatives of the programs: "For $q=9$,
$N=17$ there are $495$ profiles in $35$ classes."  Formal: as `Fact_step1_q7`, for `reps9`
(the 35 representatives of `c9_classes.json`).  (The count `495` is not included.) -/
def Fact_step1_q9 : Prop :=
  (∀ i : Fin reps9.length, IsAdmissibleProfile 9 17 (profileOfList 9 (reps9.get i))) ∧
  (∀ (i j : Fin reps9.length) (f : Bool) (r : ZMod 9),
    profileOfList 9 (reps9.get i) = profileOfList 9 (reps9.get j) ∘ dihedral f r → i = j) ∧
  (∀ a : ZMod 9 → ℕ, IsAdmissibleProfile 9 17 a →
    ∃ (i : Fin reps9.length) (f : Bool) (r : ZMod 9),
      a = profileOfList 9 (reps9.get i) ∘ dihedral f r)

end CapsetPaper.Shannon
