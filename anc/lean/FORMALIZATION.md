# Formalization inventory: *Euclidean prices for tensors and graphs* (v2–v8)

This document lists what the Lean 4 development proves, in the numbering of version 2 of the
paper (§9 uses the numbering of version 8).  Version 3 keeps every number of version 2 and adds material that packages 2–2.4 do not formalize (§5).
Version 4 keeps every number of version 3 and adds Theorem 8.23, Corollary 8.24 and Proposition 8.25;
the first two are formalized (§1, §6), the third not before package 2.5.
Version 5 keeps every number of version 4.  It adds results that packages 2.2–2.4 do not formalize, proves Theorem 8.3
(the hypothesis H14) on paper, and replaces H15 by certificates; the Lean code is that of package
version 2.2 (§7).
Version 6 keeps every theorem-like number of version 5 and adds results that package 2.4 does not formalize; package
version 2.4 adds Lean bridges that derive H5, H6, H7 and H9 from restated theorems of OpenAI's Lean library (§8).
Versions 7 and 8 keep every theorem-like number of version 6; version 7 adds Lemma 8.36 and Section 9.6, and
version 8 adds Section 8.8.  Package version 2.5 proves Theorem 8.3 and formalizes most results added in
versions 3–8 (§9).  Package version 2.6 changes no paper version: it formalizes Theorem 8.31, Corollary 8.32 and,
for the census of version 5, Theorem 8.34, and proves H15; this goes beyond what Appendix B of version 8
describes, and §10 is authoritative for it.
The document lists:
1. the paper-to-Lean key;
2. the named hypotheses;
3. every difference in form between a Lean statement and the paper's;
4. what is not formalized;
5. the additions of version 3, which packages 2–2.4 do not formalize;
6. the additions of version 4: Theorem 8.23 and Corollary 8.24 are formalized, the rest is not before
   package 2.5;
7. the changes of version 5;
8. the changes of version 6: the bridges for H5, H6, H7 and H9;
9. versions 7 and 8, and package version 2.5: Theorem 8.3, Sections 7.5–7.7, 8.6, 8.8 and 9.6, and
   Lemmas 8.33 and 8.36;
10. package version 2.6: Theorem 8.31, Corollary 8.32, Theorem 8.34 (census of version 5) and the proof of H15.

Building and checking are described in `README.md`.  Lean names are given relative to the
namespace `CapsetPaper`, and file paths relative to `CapsetPaper/`.

## 1. Paper-to-Lean key

Each statement is a `def … : Prop` in a statement file, frozen before the proofs; its SHA-256 is in
`tools/STATEMENT_HASHES.txt`.  A theorem proves it with exactly that type.  This is checked by
`tools/axioms/TypeCheck.lean`: all 100 statements with a theorem, including the two added in
version 2 and the six added in version 4, report `AUDIT EXACT`; the 101st statement, Theorem 8.3, is H14 (version 5 proves it on paper, in Appendix C; in packages 2.2–2.4 it remains a named hypothesis, §7, and package 2.5 proves it from H3, §9).  Package 2.5 adds 61 statements, listed in §9, and package 2.6 adds 10, listed in §10.  The hypotheses column lists the premises of the statement: the
named hypotheses of §2 below, written `H1`–`H15`, and the computational hypotheses `ConeCert`,
`Search4D` and `B45Unsat`.

**Numbering in §8.**  Version 2 inserts Proposition 8.10 (Proposition L).  The old 8.10–8.14
become 8.11–8.15.  The Lean identifiers keep the version 1 numbers, so for example
`PartII.Theorem_8_11_i` is Theorem 8.12 (i) of version 2.

### Part I (§§1–7; statements in `PartI/Statements.lean`)

| paper | statement | theorem | hypotheses | file |
|---|---|---|---|---|
| Theorem A | `PartI.TheoremA` | `PartI.theoremA` | ConeCert, H1 (k, k̄), H2–H6, H9, H10 (k̄) | `PartI/Proof/Theorems.lean` |
| Theorem B | `PartI.TheoremB` | `PartI.theoremB` | ConeCert, H1 (k, k̄), H2–H6, H9, H10 (k̄) | `PartI/Proof/Theorems.lean` |
| Proposition 1.1 | `PartI.Prop1_1` | `PartI.Euclid.prop_1_1` | H1, H4–H8, H11 | `PartI/Euclid/Outside.lean` |
| Lemma 2.1 | `PartI.Lemma2_1` | `PartI.lemma2_1` | H1, H5 | `PartI/Proof/Lemma2_1.lean` |
| Lemma 2.2 | `PartI.Lemma2_2` | `PartI.lemma2_2` | H1, H2, H5, H6 | `PartI/Proof/Lemma2_2.lean` |
| Lemma 2.3 | `PartI.Lemma2_3` | `PartI.lemma2_3` | — | `PartI/Proof/Lemma2_3.lean` |
| Lemma 3.1 | `PartI.Lemma3_1` | `PartI.lemma3_1` | — | `PartI/Proof/Lemma3_1.lean` |
| Proposition 3.2 | `PartI.Prop3_2` | `PartI.prop3_2` | H1, H4, H5 | `PartI/Proof/Prop3_2.lean` |
| Corollary 3.3 | `PartI.Cor3_3` | `PartI.cor3_3` | H1, H4, H5, H6 | `PartI/Proof/Cor3_3.lean` |
| Lemma 3.4 | `PartI.Lemma3_4` | `PartI.Euclid.lemma_3_4` | H1, H4–H7, H11 | `PartI/Euclid/EuclidPoint.lean` |
| Lemma 3.5 | `PartI.Lemma3_5` | `PartI.Euclid.lemma_3_5` | H1, H8 | `PartI/Euclid/Generic.lean` |
| Lemma 4.1 | `PartI.Lemma4_1` | `PartI.Euclid.lemma_4_1` | — | `PartI/Euclid/FlatAdm.lean` |
| Lemma 4.2 | `PartI.Lemma4_2` | `PartI.Euclid.lemma_4_2` | — | `PartI/Euclid/FlatIneq.lean` |
| Proposition 4.3 | `PartI.Prop4_3` | `PartI.prop4_3` | H1, H2, H5, H6, H9 | `PartI/Proof/Prop4_3.lean` |
| Proposition 4.5 | `PartI.Prop4_5` | `PartI.prop4_5` | H1, H2, H5, H6 | `PartI/Proof/Prop4_5.lean` |
| Theorem 4.6 | `PartI.Thm4_6` | `PartI.thm4_6` | H1, H2, H4, H5, H6, H9 | `PartI/Proof/Cor3_3.lean` |
| Lemma 5.1 | `PartI.Lemma5_1` | `PartI.Euclid.lemma_5_1` | H1 | `PartI/Euclid/Dist.lean` |
| Lemma 5.2 | `PartI.Lemma5_2` | `PartI.Euclid.lemma_5_2` | H1 (k, k̄), H3, H10 (k̄) | `PartI/Euclid/TripodBound.lean` |
| Lemma 5.3 | `PartI.Lemma5_3` | `PartI.Euclid.lemma_5_3` | — | `PartI/Euclid/WMono.lean` |
| Lemma 5.4 | `PartI.Lemma5_4` | `PartI.lemma5_4` | H1, H2, H5, H6, H9 | `PartI/Proof/Lemma5_4.lean` |
| Proposition 5.5 | `PartI.Prop5_5` | `PartI.prop5_5` | H1, H2, H5, H6, H9 | `PartI/Proof/Lemma5_4.lean` |
| Lemma 6.1 | `PartI.Lemma6_1`, `PartI.Lemma6_1_bridge` | `PartI.Euclid.lemma_6_1`, `PartI.Euclid.lemma_6_1_bridge` | — | `PartI/Euclid/Coverage.lean` |
| Lemma 7.1 | `PartI.Lemma7_1` | `PartI.Euclid.lemma_7_1` | — | `PartI/Euclid/FlatFail.lean` |

* k̄ is `AlgebraicClosure k`, and H3 is `H_field k k̄`.
* Definition 4.4 is `PartI.IsConeConfig` (alias `PartI.Def4_4`, `PartI/Defs.lean`).
* The in-text claims formalized by earlier work are `Staircase.staircase_covers_quarter_disk`
  (`Staircase.lean`, the 21 points of Lemma 6.1), `TreeCriterion.tree_criterion_iff` (the
  criterion of §7.3, `TreeCriterion.lean`) and `HarmonicMean.one_sub_sq_mem_Icc` (the range in
  Lemma 5.2, `HarmonicMean.lean`).
* Remark 7.2 is not formalized (§4).

### Part II (§8 and §10.2; statements in `PartII/Statements.lean` unless noted)

| paper (v2) | statement | theorem | hypotheses | file |
|---|---|---|---|---|
| Theorem C | `PartII.TheoremC` | `theoremC` | H1, H5, H6, H13–H15 (package 2.6: without H15, `PartII.TheoremC_noH15`, §10) | `PartII/TheoremC.lean` |
| Proposition 8.2 | `PartII.Proposition_8_2` | `prop_8_2` | H13 | `PartII/Prop82.lean` |
| Theorem 8.3 | `PartII.Theorem_8_3` | assumed in packages 2.2–2.4: it is H14 (`∀ K, H_zhou K`); package 2.5: `PartI.QH.partII_theorem_8_3_of_H_field` (§9) | H14; package 2.5: H3 (§9) | package 2.5: `PartI/QH/NoZhou.lean`, `PartII/Zhou/Main.lean` |
| Proposition 8.4 | `PartII.Proposition_8_4` | `prop_8_4` | H1, H5, H6, H14 | `PartII/Prop84.lean` |
| Lemma 8.5 | `PartII.Lemma_8_5` | `PartII.lemma_8_5` | — | `PartII/Lemma85.lean` |
| Theorem 8.6 (i) | `PartII.Theorem_8_6_i` | `PartII.theorem_8_6_i` | — | `PartII/Theorem86CAT.lean` |
| Theorem 8.6 (ii) | `PartII.Theorem_8_6_ii` | `theorem_8_6_ii` | H1, H5, H6, H13, H14 | `PartII/Theorem86ii.lean` |
| Corollary 8.7 | `PartII.Corollary_8_7` | `corollary_8_7` | H1, H5, H6, H13, H14; H15 for three graphs (package 2.6: without H15, `PartII.Corollary_8_7_noH15`, §10) | `PartII/Cor87.lean` |
| Lemma 8.9 | `PartII.Lemma_8_9` | `PartII.lemma_8_9` | — | `PartII/Lemma89.lean` |
| Proposition 8.10 (Proposition L) | `PartII.Proposition_L` (`PartII/PropLStatement.lean`) | `PartII.proposition_L` | — | `PartII/PropLProof.lean` |
| Proposition 8.11 (a) | `PartII.Proposition_8_10_a` | `prop_8_10_a` | H14 (upper bound only) | `PartII/G10.lean` |
| Proposition 8.11 (b) | `PartII.Proposition_8_10_b` | `PartII.prop_8_10_b` | — | `PartII/Prop810.lean` |
| Theorem 8.12 (i) | `PartII.Theorem_8_11_i` | `PartII.theorem_8_11_i` | — | `PartII/Theorem811.lean` |
| Theorem 8.12 (ii) | `PartII.Theorem_8_11_ii` | `PartII.theorem_8_11_ii` | — | `PartII/Lemma85.lean` |
| Theorem 8.12 (iii) | `PartII.Theorem_8_11_iii` | `theorem_8_11_iii` | H1, H5, H6, H13, H14 | `PartII/G10.lean` |
| Lemma 8.14 | `PartII.Lemma_8_13` | `PartII.lemma_8_13` | — | `PartII/Lemmas.lean` |
| Theorem 8.15 | `PartII.Theorem_8_14` | `PartII.theorem_8_14` | — | `PartII/StarCAT0.lean` |
| Proposition 10.4 | `PartII.Proposition_10_4` | `PartII.Maj.prop_10_4` | — | `PartII/Maj/Main.lean` |
| Evidence for Conjecture 10.3 | `PartII.Conj_10_3_evidence` (`PartII/Conj103.lean`) | `PartII.conj_10_3_evidence`; also `PartII.Lm_eq_of_n` | H13 (lower bound), H14 (upper bound) | `PartII/Conj103.lean` |
| Theorem 8.23, the chain `L ≤ κ ≤ κ_P ≤ κ_m ≤ 9t/4` | `PartII.Theorem_8_23_chain` (`PartII/Colour/Statements.lean`) | `PartII.theorem_8_23_chain` | — | `PartII/Colour/Main.lean` |
| Theorem 8.23, the equivalence of (i)–(iv) | `PartII.Theorem_8_23_equiv` (`PartII/Colour/Statements.lean`) | `PartII.theorem_8_23_equiv` | — | `PartII/Colour/Main.lean` |
| Theorem 8.23, the gap `1/(200t²)` | `PartII.Theorem_8_23_gap` (`PartII/Colour/Statements.lean`) | `PartII.theorem_8_23_gap` | — | `PartII/Colour/Gap.lean` |
| Corollary 8.24, `κ_P(Λ(X))` | `PartII.Corollary_8_24_kappaP` (`PartII/Colour/Statements.lean`) | `PartII.corollary_8_24_kappaP` | — | `PartII/Colour/Cor.lean` |
| Corollary 8.24, class two: `τ(Λ(X)) < 9n/4` | `PartII.Corollary_8_24_tau_lt` (`PartII/Colour/Statements.lean`) | `PartII.corollary_8_24_tau_lt` | H1, H5, H6, H14 | `PartII/Colour/Cor.lean` |
| Corollary 8.24, `τ(Λ(X)) = 9n/4` iff `X` is 3-edge-colourable | `PartII.Corollary_8_24_tau_iff` (`PartII/Colour/Statements.lean`) | `PartII.corollary_8_24_tau_iff` | H1, H5, H6, H13, H14 | `PartII/Colour/Cor.lean` |

* **Theorem C and Theorem 8.12** cover `m ∈ {3, 4, 5, 6, 7}`, that is, `C̄₇, C̄₉, C̄₁₁, C̄₁₃, C̄₁₅`,
  with `τ(C̄₁₃) = 1125/28` and `τ(C̄₁₅) = 867/16` new in version 2.
* **Definitions:** Definition 8.1 (`PartII.ω`, `PartII.crossWeight`, `PartII.L`) and Definition 8.13,
  the rows (`PartII/Defs.lean`).
* **Certificates:** Theorems 8.6 (i) and 8.12 (i) and Corollary 8.7 rest on certificate data that
  the kernel checks (`PartII/Box/Data/`, `PartII/Data/`). No computational hypothesis is involved.
* **Proposition 10.4** follows from `PartII.prop_10_4_of_maj` (`PartII/Prop104.lean`) and the
  vertex form of Reshetnyak's majorization theorem, `PartII.Maj.polygon_majorization :
  PartII.PolygonMaj`.
* **Conjecture 10.3:** `Lm_eq_of_n` is the identity `L_m = (n−3)(n+2)²/(4(n+1))` for `n = 2m+1`.
  The conjecture itself is not formalized.
* **Not formalized:** Remark 8.8, Observation 10.1, Question 10.2, Remark 10.5 and Conjecture 10.6
  (§4).

### Part III (§9; statements in `PartIII/Statements.lean`, namespace `Shannon`)

| paper | statement | theorem | hypotheses | file |
|---|---|---|---|---|
| Theorem D | `Shannon.MainThm_D` | `Shannon.mainThm_D` | — | `PartIII/Proofs/Record.lean` |
| Theorem 9.1 | `Shannon.Thm_9_1` | `Shannon.thm_9_1` | — | `PartIII/Proofs/Record.lean` |
| Theorem 9.2 | `Shannon.Thm_9_2` | `Shannon.thm_9_2` | Search4D | `PartIII/Proofs/Thm92.lean` |
| — lower bounds | `Shannon.Thm_9_2_lower` | `Shannon.thm_9_2_lower` | — | `PartIII/Proofs/Counting.lean` |
| — case `q = 7` | `Shannon.Thm_9_2_q7` | `Shannon.thm_9_2_q7` | Search4D (`q = 7`) | `PartIII/Proofs/Thm92.lean` |
| — case `q = 9` | `Shannon.Thm_9_2_q9` | `Shannon.thm_9_2_q9` | Search4D (`q = 9`) | `PartIII/Proofs/Thm92.lean` |
| Theorem 9.3 | `Shannon.Thm_9_3` | `Shannon.thm_9_3` | B45Unsat | `PartIII/Proofs/Thm93.lean` |
| — the equivalence | `Shannon.Thm_9_3_equiv` | `Shannon.thm_9_3_equiv` | — | `PartIII/Proofs/Correspondence.lean` |
| Corollary 9.4 | `Shannon.Cor_9_4` | `Shannon.cor_9_4` | B45Unsat | `PartIII/Proofs/Thm93.lean` |
| — "if" | `Shannon.Cor_9_4_if` | `Shannon.cor_9_4_if` | — | `PartIII/Proofs/Boxes.lean` |
| Lemma 9.5 | `Shannon.Lemma_9_5` | `Shannon.lemma_9_5` | — | `PartIII/Proofs/Window.lean` |
| Lemma 9.6 | `Shannon.Lemma_9_6` | `Shannon.lemma_9_6` | — | `PartIII/Proofs/Window.lean` |
| Proposition 9.7 | `Shannon.Prop_9_7` | `Shannon.prop_9_7` | — | `PartIII/Proofs/Counting.lean` |
| Remark 9.8 | `Shannon.Remark_9_8` | `Shannon.remark_9_8` | — | `PartIII/Proofs/Record.lean` |
| Lemma 9.10 | `Shannon.Lemma_9_10` | `Shannon.lemma_9_10` | — | `PartIII/Proofs/Boxes.lean` |
| §9.1: `α(C̄₇^{⊠5}) ≤ 39`, `α(C̄₉^{⊠5}) ≤ 36` | `Shannon.Fact_fifth_power_upper` | `Shannon.fact_fifth_power_upper` | Search4D | `PartIII/Proofs/Thm92.lean` |
| proof of Theorem 9.1: `|P| = 35` | `Shannon.Fact_PRec` | `Shannon.fact_PRec` | — | `PartIII/Proofs/Record.lean` |
| §9.2: `α(C̄₇^{⊠3}) = 8` | `Shannon.Fact_alpha_C7_cube` | `Shannon.fact_alpha_C7_cube` | — | `PartIII/Proofs/Cube7.lean` |
| §9.2: labeling of `C_q` | `Shannon.Fact_Cq_labeling` | `Shannon.fact_Cq_labeling` | — | `PartIII/Proofs/Basic.lean` |
| §9.2: independent ⟺ separated | `Shannon.Fact_indep_iff_separated` | `Shannon.fact_indep_iff_separated` | — | `PartIII/Proofs/Basic.lean` |
| §9.2: `α₁, α₂, α₃` | `Shannon.Fact_alpha_small` | `Shannon.fact_alpha_small` | — | `PartIII/Proofs/Cube7.lean` |
| §9.2: `F_i` from the profile | `Shannon.Fact_F_profile` | `Shannon.fact_F_profile` | — | `PartIII/Proofs/Window.lean` |
| §9.4, Step 1 (`q = 7`, `q = 9`) | `Shannon.Fact_step1_q7`, `Shannon.Fact_step1_q9` | `Shannon.fact_step1_q7`, `Shannon.fact_step1_q9` | — | `PartIII/Proofs/Step1Facts.lean` |
| §9.5: orthant sets ⟺ `μ` condition | `Shannon.Fact_orthant_iff_mu` | `Shannon.fact_orthant_iff_mu` | — | `PartIII/Proofs/Correspondence.lean` |
| §9.5: orthant sets ⟺ good boxes | `Shannon.Fact_orthant_iff_good` | `Shannon.fact_orthant_iff_good` | — | `PartIII/Proofs/Correspondence.lean` |

### Classical results (proved, not assumed)

| result | statement | theorem | file |
|---|---|---|---|
| Strassen's duality theorem | `StrassenDuality` (`Spectral/Point.lean`) | `strassenDuality` | `Tensor/Strassen/Main.lean` |
| Fekete's limit for `R̃` | `Tensor.AsymptoticRankIsLimit` (`Tensor/Basic.lean`) | `Tensor.asymptoticRankIsLimit_exact` | `Tensor/AsymptoticRank.lean` |
| `R̃(T(G,n)) = n^{τ(G)}` | `TauSpec` (`Tensor/Graph.lean`) | `tauSpec` | `Tensor/GraphLemmas.lean` |
| mean width of three planar points | `MeanWidthThreePoints` (`Spectral/MeanWidth.lean`) | `Geom.meanWidthThreePoints_proof` | `Metric/Proof/MeanWidth3.lean` |
| CN inequality ⟺ triangle comparison [BH, Ex. II.1.9(1)] | `Geom.CAT0_iff_comparison` (`Metric/CAT0.lean`) | `Geom.CAT0_iff_comparison_proof` | `Metric/Proof/CAT0Comparison.lean` |
| 21 facts of metric geometry ([BH], [FLS07], [BN08], §2.4) | `Metric/Library.lean` | one theorem each | `Metric/Proof/` |
| polygon majorization (Reshetnyak, vertex form) | `PartII.PolygonMaj` (`PartII/Prop104.lean`) | `PartII.Maj.polygon_majorization` | `PartII/Maj/Main.lean` |

The 21 facts of metric geometry are:
* CAT(0) spaces are uniquely geodesic;
* projection onto complete convex sets exists and is 1-Lipschitz;
* the angle triangle inequality, and strict angles;
* first variation;
* the completed space of directions exists and is CAT(1);
* CAT(1) unique geodesics and angle comparison;
* Euclidean cones exist; Berestovskii's theorem; cone sectors; antipodal points in cones;
* ultralimits exist and are complete and geodesic;
* CAT(0) ⇒ Ptolemaic; the Berg–Nikolaev inequality; Stewart comparison; the book rows;
* ℝ-trees are CAT(0); ℓ₂ products of CAT(0) spaces are CAT(0).

## 2. Named hypotheses

External results enter only as premises of the statements, never as axioms.  Each is a `Prop`
parametrized by the field `K` (H3 by a pair of fields).  Sources:
* [E] *Euclidean geometry in the asymptotic spectrum of tensors*;
* [N] *The matrix multiplication exponent is nine fourths*;
* [C] *Circuit lower bounds for Hamiltonian cycle and the permanent*;
* [A] *Arithmetic tensor geometry* (cited for H9 from version 5 on).

H1–H12 are stated in §2.3 of the paper (file `Hyp/PartI.lean`), and H13–H15 in §8.1
(`Hyp/PartII.lean`).

| label | paper | source | Lean form |
|---|---|---|---|
| H1 | Price calculus | [E, §2.2] | `H_calc K = H_calc_tree ∧ H_calc_move ∧ H_calc_site ∧ H_calc_quotient`: the tree bound (4) `diam(S) ≤ δ(S) ≤ ∑_tree d` for spectral points; moving indices changes `F.priceAt` by at most `∑ d(xᵢ,yᵢ) log qᵢ`; legs at one party have price 0; every spectral point `F` on `J` gives a spectral space on the metric quotient `(J, d_F)` with the same prices |
| H2 | Limits | [E, §2.3] | `H_limits K = H_limits_completion ∧ H_limits_ultralimit`: every completion of a spectral space carries prices that are limits of prices; every model of a pointed ultralimit (scale factors `s_n > 0`, ultrafilter on `ℕ`) carries prices `lim_ω s_n H_n` |
| H3 | Scalar extension | [E, Lemma 2.3] | `H_field k K` (`[Algebra k K]`): for every family of tensors over `k`, the value vectors of spectral points over `k` and over `K` coincide |
| H4 | Exact extension | [E, Thm 3.1(2)] | `H_star K`: `g_F(w)` (`gF`) is the least value of `∑ⱼ wⱼ d_{F'}(p, j)` over extensions `F'` of `F` to `Option J` (`IsLeast`) |
| H5 | Geodesic extension | [E, Cor 3.4] | `H_geod K = H_geod_embed ∧ H_geod_convex`: embedding into a complete uniquely geodesic spectral space with prices unchanged; prices convex along simultaneous constant-speed geodesics |
| H6 | Curvature | [E, Thm 4.3] | `H_cat K`: a complete geodesic metric space carrying spectral-space prices is CAT(0) |
| H7 | Euclidean prices | [E, Thm 1.1] | `H_euclid K`: the plane `EuclideanSpace ℝ (Fin 2)` carries spectral-space prices with `δ(S) = meanWidth S` for every finite `S` of positive diameter |
| H8 | Closure | [E, Lemma 2.1] | `H_zariski K`: a price bound on nonzero tensors of a set `A` of coefficient arrays, at a fixed placement, holds on `zariskiClosure A` |
| H9 | Patch law | [A, Thm 4.2] (version 5); [C, proof of Lemma 2.2] (versions 2–4) | `H_patch K`: for a flat chart `e : Q → ℝ^m` (`Geom.IsFlatChart`), `δ(V) = meanWidth (e V)` for finite nonempty `V ⊆ Q` |
| H10 | Tripod principle | [N, Prop 8.1] | `H_tripod K` (`[IsAlgClosed K]`): sites with `d(xᵢ,xⱼ) = αᵢ + αⱼ`, `αᵢ ≥ 0`, have `D*(α) ≤ δ(x)` |
| H11 | Hull determination | [N, Lemma 5.2] | `H_hull K`: if `f : Y → Y'` (both Hadamard) preserves the prices of nonzero tensors placed in `A`, then some `g` agrees with `f` on `A` and is isometric and price-preserving on `geodClosedConvexHull A` |
| H12 | Square matrix multiplication | [N, Cor 1.2] | `H_square K`: `R̃(T_n) = n^{9/4}` for `n ≥ 2` (used by no formalized statement) |
| H13 | Rectangular exponent | Lean library of [N], `…Rectangle.Consequences.minimum` | `H_rect K`: `exp ω(ln i, ln j, ln k) ≤ R̃(mmTensor i j k)` for positive `i, j, k` (the full equality is `H_rect_full`, not assumed) |
| H14 | Zhou's quadratic mass inequality | [Zhou26, Lemma 5.1]; paper Theorem 8.3, proved in Appendix C of version 5 (not formalized before package 2.5; package 2.5 proves it, §9) | `H_zhou K`: `C(d_F) ≤ 1 ∧ 1 = δ_F(V)` for every spectral point `F` on a finite `V` (`τ(K_N) ≤ N²/4` is `H_zhou_KN`, used by no formalized statement) |
| H15 | Odd cycles with attached bipartite graphs | [WCLG26, Cor 21]; version 5 replaces it by certificates (§7); package 2.6 proves it (§10) | `H_wclg K`: for `G` an odd cycle with attached bipartite subgraphs as in the paper and a cycle vertex meeting no attached edge, `τ(G) = L(G) = ω(|E| − 2, 1, 1)` |

Package 2.5 adds two named hypotheses for cited theorems (§9.3): `PartII.HasLargeSetSTS`, the existence of large
sets of Steiner triple systems [Lu83, Lu84, Teirlinck91], for the Johnson graphs among the examples after
Corollary 8.21, and `PartI.QH.H_liu_odd_first`, Liu's bound [Liu26, Theorem 4.1], for the uniform bound in
Remark 7.9.

### Computational hypotheses

Each states a computation's result as an exact mathematical proposition.  The programs and
certificates are in the paper's ancillary directory `anc/`.

* **`ConeCert`** (`CompHyp/ConeCert.lean`; premise of Theorems A and B).
  * Statement: for each of the 23 points of Table 2, with weights `(1, â, b̂)`, and for charts F
    (`r₁ = ν`) and B (`r₁ = 1/ν`, as excesses over `r₁`), every point
    `(θ₁₂, θ₂₃, θ₁₃, σ, ν) ∈ [θ₁₂^min, π] × [θ₂₃^min, π] × [θ₁₃^min, π] × [0,1]²` is certified:
    first-variation infeasible, or bounded by `D*` and the distances, or side-certified against
    every adversary datum.
  * Checker: `anc/exact/check_cert.py` (with `checklib.py`, `cert.py`, `ia.py`, `dualn.py`)
    verifies the 46 certificates `anc/exact/certificates/*.cert.xz` *box by box*, in
    floating-point interval arithmetic with outward rounding (all 46 PASS, 33,409,769 leaves).
  * The pointwise exact-real statement follows from the PASS run modulo these trusted items:
    * interval soundness, including the assumption that the platform's `cos`, `sin` and `arccos`
      are accurate to `1e-13` relative;
    * the tree traversal and the library hashes;
    * the mathematics used inside the checker.
* **`Search4D`** (`CompHyp/Search4D.lean`, objects in `PartIII/CountMatrix.lean`; premise of the
  cases `q = 7, 9` of Theorem 9.2).
  * Statement: for `q = 7, N = 18` (10 class pairs) and `q = 9, N = 17` (630 class pairs), no
    canonical count matrix admits a normalized completion.
  * Programs: the C programs `anc/shannon/src/{cntcanonE,cntcanonq,sub18f,subq}.c` and the
    re-enumerations `verify_*`.
  * Logs: 1,456,271 and 12,744,052 canonical matrices, `sat=0`.
* **`B45Unsat`** (`CompHyp/B45.lean`; premise of Theorem 9.3 and of the "only if" of Corollary 9.4).
  * Statement: the 71 CNF formulas `goodboxCnf 4 5 case fix` are unsatisfiable. `goodboxCnf` is a
    Lean copy of `anc/shannon/src/goodbox_mu2.py`.
  * Verification: CaDiCaL LRAT proofs checked by `cake_lpr`
    (`anc/shannon/certificates/lrat_certificates.txt`).
  * Export check: the identity of the Lean formulas with the shipped files is checked by
    `tools/b45/check_b45_export.sh` (compiled evaluation and SHA-256; 71/71).

## 3. Differences in form

Conventions that apply throughout:
* **Fields.** "Over every field" is `∀ (k : Type u) [Field k]`, and the hypotheses are premises at
  that field.
* **Indexing.** The paper's indices 1, 2, 3 are `0, 1, 2 : Fin 3`, and weights are written
  `![w₁, w₂, w₃]`.  Logarithms are `Real.logb 2`.  Since `logb 2 0 = 0`, prices of zero tensors are
  junk values, and every axiom concerns nonzero tensors.
* **Spectral spaces.** No difference in version 2.  The definition (`Spectral/Space.lean`) is
  [E]'s, including the clause that a nonzero tensor whose indices all sit at one site has price 0
  (`price_site`), which version 2 of the paper also has in its definition (§2.2).  Version 1
  listed this clause only under H1.
* **Universes.** Metric spaces, party sets and leg sets live in `Type`.  The CAT(0) spaces of
  Theorem 8.6 (i) range over every universe.
* **CAT(0)** is defined by the CN inequality (`Geom.IsCAT0`); its equivalence with triangle
  comparison is `CAT0_iff_comparison`.
* **Asymptotic rank** is defined as `inf_{m ≥ 1} R(T^{⊗m})^{1/m}`.  That this is the limit is
  `AsymptoticRankIsLimit`, stated for nonempty party sets: for the empty party set the sequence
  can fail to converge.
* **τ(G)** is defined with `n = 2`, as `τ(G) = log₂ R̃(T(G,2))`; independence of `n` is `TauSpec`.
* **Strassen's duality** (`StrassenDuality`) assumes at least two parties; with fewer there are no
  spectral points.
* **Computational results** take their computational hypothesis as a premise.  Unconditional
  parts are separate statements (`Thm_9_2_lower`, `Thm_9_3_equiv`, `Cor_9_4_if`).

### Hypotheses

* **H1** is used at `k` and at `k̄` in Lemma 5.2 and Theorems A and B.  No difference in
  version 2, whose §2.3 says so: "The source states (H1) for every field; Lemma 5.2, and through
  it Theorems A and B, use it both over the base field and over its algebraic closure."
  The quotient clause over `k̄` turns the spectral point given by H3 into a spectral space to
  which H10 applies.
* **H1, moving-indices and single-site clauses:** stated for placements at the parties of a
  spectral point; sites of a spectral space are covered through the local form.
* **H1, quotient clause:** only the direction used, from a spectral point to a spectral space.
* **H2:** stated for every model of the completion or the ultralimit, rather than for one
  construction.  Only ultrafilters on `ℕ` are used, which is weaker than [E] and covers the
  paper's uses.  Rescaling is by explicit factors `s_n`.
* **H4:** the extension party `p` is `none : Option J`; "with a trivial leg at `p`" is
  `extendTrivial`; "minimum" is `IsLeast`.
* **H5, convexity:** stated in every spectral space ([E]'s generality).
* **H7:** stated as `δ = meanWidth` (equivalent to the paper's formulation via the local form).
  "For three points it is `W`" is `MeanWidthThreePoints`, which is proved.  The same holds for the
  last sentence of **H9**.
* **H8:** formats are coefficient arrays on `∏ᵢ Fin (qᵢ)`, and the bound concerns nonzero tensors.
* **H10:** the sites need not be distinct.  The paper's remark that H10 holds over every field is
  derived from H3, not assumed.
* **H11:** a price-preserving isometric *embedding* of the hull fixing the data, which [N, Lemma
  5.2] implies.  That its image is the hull of `f(A)` is not assumed (and not needed).
* **H12:** for `n ≥ 2`.
* **H13:** the lower bound only.  "Only for graphs with `L(G) > maxcut(G)`" describes where it is
  used, and is not part of the hypothesis.
* **H14:** `H_zhou` keeps the conjunct `1 = δ_F(V)` for literalness, though it follows from the
  definitions.
* **H15:** the graph shape is spelled out:
  * an odd cycle;
  * 2-colourable subgraphs, each meeting the cycle in at most one vertex, pairwise disjoint off
    the cycle;
  * covering all edges and vertices;
  * a cycle vertex meeting no attached edge.

### Part I

* **Theorem A** states both sentences: the tensor form, and the quarter disk `⊆ ExactRegion k`.
* **Theorem B:**
  * "certified" means its mathematical content: the cone inequality for the verified weights
    `(1, â, b̂)` of `certTable`, the smallest doubles at least the Table 2 decimals;
  * the rectangles use the decimals;
  * "to the printed precision" means that some point of the union has `|r² − r₀²| ≤ 0.0005` and
    angle within `0.05°`.  No difference in version 2, which says "to the printed precision".
    Version 1 did not, and read exactly its clause fails at 17.3° and at 15.0°.
* **Proposition 1.1:** "generic tensors have `Q`" means outside a proper Zariski-closed subset of
  the coefficient space (`GenericallyHolds`).  The format `D × ⌊D^a⌋ × ⌊D^b⌋` is `formatDab`.
* **Lemma 2.2:**
  * stated for every model of the tangent space `Y_y` and of `Σ̄_y Y`, with the index `n` scaled by
    `n + 1`;
  * part (i) does not depend on the model of `Σ̄_y Y`;
  * models of `Σ̄_y Y` exist when a nontrivial geodesic issues from `y`.
* **Lemma 2.3:**
  * `ζ_m ≤ π` is allowed; the formulas are claimed for `ζ_m < π`, and (6) for `0 < ζ₁, ζ₂ < π`;
  * the degenerate sentences are as stated;
  * the cone is over a space of diameter at most `π`.
* **Lemma 3.1, Proposition 4.5:** weights in `ℝ³_{≥0}`.
* **Corollary 3.3, Theorem 4.6:** `D` is a real number `≥ 1`.  No difference in version 2, which
  says so.  Version 1 left the range implicit; for `D < 1` the claim fails.
* **Lemma 3.4:** `P` is any price structure as in H7, and `F` is the spectral point with
  `log F(T) = H(T; x)/W(x)`.
* **Lemma 4.2:** Euclidean spaces are `ℝⁿ` for every `n`.
* **Lemma 5.2:**
  * the Gromov arms are `Metric.gromovProduct`;
  * the second part is calculus on `ℝ³_{>0}`, coordinatewise;
  * H1 is assumed at `k` and `k̄`.
* **Lemma 5.3:** the derivative clause uses the two-sided derivative, also at the boundary
  `R_a, R_b, h = 0`, where the formula is evaluated slightly outside the paper's domain.  The
  clause is vacuous where the derivative does not exist.
* **Lemma 5.4:** the open segment is `geodSeg pᵢ pⱼ ∖ {pᵢ, pⱼ}`.
* **Proposition 5.5:**
  * (A1) and (A2) are claimed for all `ζ`, and (A3) and (A4) for `0 < ζ < π`;
  * "`δ ≥ min{…}`" is stated as: every lower bound of the bracket over the admissible data is at
    most `δ`.
* **Lemma 6.1:** over the Table 2 points with `a² + b² < 9/10`.  The bridge lemma ties them to the
  21-point list of `Staircase.lean`.

### Part II

* **Theorem 8.3** is H14 over every field. In packages 2.2–2.4 it is assumed, not proved; package 2.5
  proves it (§9).
* **Lemma 8.5:** "metric tree" is `Geom.IsRTree`.
* **Theorem 8.6 (i):** "the graphs of Table 5" are those isomorphic to one of the ten listed graphs
  (`InTable5`, with the vertex labels of the census files).
* **Corollary 8.7:** H15 is required exactly when `G` is `K₃ ⊔ K₂`, `K₃ ⊔ P₃` or `paw ⊔ K₂` up to
  isolated vertices (`IsWCLGCase`).
* **Proposition 8.10 (Proposition L):**
  * "arcs of the cycle of sides" are sets of consecutive vertices of `ℤ/(2m+1)` in the order
    `0, 1, …, 2m` (`IsCycArc`), not arcs of the graph `C̄_{2m+1}`.  This matters for `m = 2`,
    where `C̄₅` is itself a 5-cycle;
  * "with `m`, `m` and `1` vertices" lists the three orders of the class sizes.
* **Proposition 8.11 (a)** is stated as four conjuncts:
  * the inequality;
  * `L = maxcut = m² − 2`;
  * the unconditional lower bound `m² − 2 ≤ τ`;
  * the upper bound `τ ≤ m² − 2` under H14.
* **Theorem 8.15:**
  * the vertices are labelled `a_i = i − 1`, `b_j = j + 3`, `c = 6`;
  * the configuration lies in `XStar = WithLp 2 (metricStar 4 1000 × metricStar 3 1000)`;
  * the decimal `8.4581…` is omitted.
* **Proposition 10.4:** convex polygons are `IsConvexPolygon` (edge directions turning
  monotonically through at most one full turn, degenerate polygons included).
* **Conjecture 10.3:** only the two-sided bound given as evidence is formalized
  (`Conj_10_3_evidence`), with H13 and H14 as premises.

### Part III

* **Standing convention:** `q = 2n+1` with `n ≥ 3`, as in §9.  This applies to Lemmas 9.5, 9.6
  and 9.10 and to the in-text facts.
* **Theorem D:** on `(cycleGraph 7)ᶜ`.  "`= 2.0361…`" is `2.0361 ≤ 35^{1/5} < 2.0362`.
* **Theorem 9.1:**
  * the decimals are stated as two-sided bounds;
  * "improves" is `17^{1/4} < 35^{1/5}`;
  * Bohman and Holzman's bound is cited, not claimed.
* **Theorem 9.2:** the full statement assumes `Search4D`.  The lower bounds and the cases `q = 7`,
  `q = 9` are separate statements.
* **Theorem 9.3:** assumes `B45Unsat`.  The equivalence of the two formulations is unconditional
  (`Thm_9_3_equiv`).  `IsOrthantType` includes independence.
* **Corollary 9.4:**
  * the "only if" assumes `B45Unsat`, and the "if" is unconditional;
  * "in particular" is read as: Zhu's method gives orthant-type sets of size `2^k + 1` iff
    `k ≥ 6`;
  * "optimal" is read as: `(2^k + 1)^{1/k}` is largest at `k = 6`.
* **Lemma 9.5:** the coordinates are an injective `Fin m → Fin d`.  The last claim is for `d ≥ 1`,
  with `⌊·⌋` as natural-number division.
* **Lemma 9.6:** `F_i(P)` is the number of pairs separated by coordinate `i` (`sepPairs`).
* **Remark 9.8:**
  * its four mathematical claims are formalized;
  * "equivalently" is stated for every additive subgroup of `ℤ₇⁵`;
  * the comparison with the literature is not formalized.
* **Lemma 9.10:** for every `k`.
* **In-text facts:**
  * the counts 28 and 495 of §9.4 are not included;
  * `Fact_orthant_iff_mu` needs `k ≥ 1`, which the paper's argument presupposes;
  * `Fact_Cq_labeling` identifies `cycleGraph q` with `C_q`.

## 4. Not formalized

* **Remarks other than Remark 9.8**, which is formalized (package 2.5 formalizes Remarks 7.9, 8.19 in part,
  9.14 and C.36: see §9):
  * Remark 7.2 and its cited bounds;
  * Remark 8.8;
  * Remark 10.5 and its unproved inequalities.
* **Observation 10.1** (numerical).
* **Conjecture 10.3:** only its evidence is formalized.
* **Conjecture 10.6.**
* **The questions:** Questions 10.2 and 10.7.
* **Prose claims outside numbered results:** comparisons with the literature, run statistics and
  timings, and the numerical tables beyond the statements above.
* **The internals of the three computations:**
  * the floating-point interval arithmetic of the Part I checker;
  * the C searches of §9.4;
  * the SAT solving and LRAT checking of §9.5.

  They enter only through the hypotheses `ConeCert`, `Search4D` and `B45Unsat` (§2).
* **Theorem 8.3**, which is H14 and assumed by design in packages 2.2–2.4 (package 2.5 proves it, §9).

## 5. Version 3 additions (not formalized before package 2.5)

Version 3 of the paper adds the following, none of which is formalized in packages 2–2.4 (package 2.5
formalizes the numbered results of Section 8.6 and the examples after Corollary 8.21, §9):
* **Section 8.6** ("Random graphs and clique decompositions"): Lemma 8.16 (clique covers),
  Proposition 8.17 (dense random graphs), Theorem 8.18 (prices of negative type and the semidefinite
  relaxation), Remark 8.19 (expanders), Proposition 8.20 (rainbow decompositions), Corollary 8.21
  with its examples (Paley graphs of square order, Latin square graphs, line graphs, Johnson graphs
  J(v,3)), and Proposition 8.22 (the line graph of the Petersen graph).  The finite checks for
  Proposition 8.22, and for two claims of §10.2, are in the ancillary directory `graphs/petersen/`.
* **The new prose of §10.2** (two open questions).
* **The footnote to Remark 9.8**, which quotes a published bound on independent subgroups
  (Guruswami and Riazanov, ISIT 2021, Theorem 1).

In package versions 2 and 2.1 the Lean statements, proofs and checks were those of version 2;
version 2.1 changed only this document.

## 6. Version 4 additions

Version 4 of the paper ends Section 8.6 with three results on graphs whose edges split into
triangles.  Package version 2.2 formalizes the first two:
* **Theorem 8.23** (`PartII.Theorem_8_23_chain`, `PartII.Theorem_8_23_equiv`,
  `PartII.Theorem_8_23_gap`): for a graph with a partition of its edges into `t` triangles,
  `L ≤ κ ≤ κ_P ≤ κ_m ≤ 9t/4`; 3-colourability is equivalent to each of `L = 9t/4`, `κ = 9t/4` and
  `κ_P = 9t/4`; and otherwise `κ_P ≤ 9t/4 − 1/(200t²)`.  No hypothesis.
* **Corollary 8.24** (`PartII.Corollary_8_24_kappaP`, `_tau_lt`, `_tau_iff`): for a cubic graph `X`
  with `n` vertices, the value of `κ_P(Λ(X))`; `τ(Λ(X)) < 9n/4` for `X` of class two, assuming
  H1, H5, H6 and H14; and `τ(Λ(X)) = 9n/4` exactly when `X` is 3-edge-colourable, assuming also H13.

The statements are in `PartII/Colour/Statements.lean` (frozen; SHA-256 in `tools/STATEMENT_HASHES.txt`);
its docstrings quote the paper and record the differences in form: a triangle is given by its
vertex set, and a partition of the edges into triangles is the structure
`PartII.IsTriangleDecomposition` (every edge lies in exactly one member).  The proofs are in
`PartII/Colour/` (`Basic`, `StepA`, `StepBC`, `Chain`, `Weights`, `Main`, `Gap`, `Cor`); they use the
formalized Lemma 8.5 and Propositions 8.2 and 8.4 of the package.

Not formalized in package 2.2: Proposition 8.25 (the uniform gap `10⁻⁶`; formalized in package 2.5, §9),
the remark after Theorem 8.23, the
paragraphs after Corollary 8.24 and Proposition 8.25 (including the NP-completeness remark, which
cites Holyer), and the rewritten prose of §8.6 and §10.2.  The finite checks quoted at the end of
Section 8.6 are in the ancillary directory `graphs/colour/`.

## 7. Version 5

Version 5 of the paper keeps every number of version 4, so the key of §1 is unchanged.  The Lean
statements, proofs and checks are those of package version 2.2; package version 2.3 changes only this
document and `README.md`.  Version 5 changes the paper in four ways that bear on this inventory.
* **Theorem 8.3 (H14) is proved on paper.**  Appendix C of version 5 proves Zhou's quadratic mass
  inequality and the bound `τ(K_N) ≤ N²/4`: over infinite fields without hypothesis, and over every
  field assuming H3.  The proof is not formalized in packages 2.2–2.4 (package 2.5 formalizes it, §9).  In
  Lean, Theorem 8.3 remains the named hypothesis
  `H_zhou` (H14), and every Lean statement that uses it takes `H_zhou` where the version 5 statement
  lists H3.  Otherwise the hypothesis lists of the statements are those of the paper.
* **H15 is replaced by certificates.**  Version 5 proves Corollary 8.7 for `K₃ ⊔ K₂`, `K₃ ⊔ P₃` and
  `paw ⊔ K₂` with exact box certificates (ancillary directory `graphs/disc3/`, also in `certificates/disc3/` of this package) instead of
  [WCLG26, Cor 21].  The certificates are not checked in Lean; the Lean statements of Theorem C
  (`PartII.TheoremC`, for every graph) and of Corollary 8.7 (for the three graphs) still take `H_wclg`
  (H15).  (Package 2.6 checks the certificates of `K₃ ⊔ K₂` in the proof of Theorem 8.31 and proves H15, §10.)
* **Sources of H4 and H9.**  Version 5 cites [E, Thm 3.1(2)] for H4, states `|J| ≥ 2` and integer
  `h` (as `H_star` does: `h : ℕ`, `1 ≤ h`; the statement is vacuous for `|J| ≤ 1`), and cites [A, Thm 4.2]
  for H9.  `H_star` and `H_patch` are unchanged.
* **Docstrings.**  The statement docstrings quote version 4 of the paper ("Paper (verbatim)"); where
  version 5 changed a statement only by replacing H14 with H3 or by the source of H4/H9, the docstring
  shows the version 4 wording.

Not formalized (new in version 5) in packages 2.2–2.4: Lemma 8.26, Proposition 8.27, Corollaries 8.28–8.30
(resistance and hardness), Section 8.7 (Theorem 8.31, Corollary 8.32, Lemma 8.33, Theorem 8.34, Remark 8.35)
and Appendix C.  Package 2.5 formalizes Lemma 8.26, Proposition 8.27, Corollary 8.28, the reductions of
Corollaries 8.29 and 8.30, Lemma 8.33 and, in part, Appendix C (§9).  Package 2.6 formalizes Theorem 8.31,
Corollary 8.32 and, for the census of version 5, Theorem 8.34 (§10).  Their computations are in the ancillary
directories `graphs/colour/`, `graphs/thmG/`, `graphs/census7/` and `graphs/disc3/`, with their own checkers; the
last three are also in the folder `certificates/` of this package, as data that Lean does not check before package
2.6 (package 2.6 checks the certificates of `graphs/census7/` and those of `graphs/thmG/` and of `K₃ ⊔ K₂` that the proof of
Theorem 8.31 uses: 105 leaves from 12 of the 16 files of `graphs/thmG/`, §10).

## 8. Version 6

Version 6 of the paper keeps every theorem-like number of version 5, so the key of §1 is unchanged.  Equation
numbers from (18) on shift by 4, and bibliography numbers from [17] on by 1; this document cites neither.  Package
version 2.4 keeps every file of version 2.3 byte for byte, except `README.md` and this document, and adds two
folders:
* `OAIBridge/` (nine modules: `OAIPoint`, `Defs`, `Defs2`, `B0`, `Geodesic`, `B2`, `B1`, `H6`, `H579`);
* `../P2Check/` (`AxH6.lean`, `AxAll.lean`): `#print axioms` for the bridge declarations, and the main statement
  spelled out.

**Bridges for H5, H6, H7 and H9.**  The theorem

```lean
theorem CapsetPaper.OAIBridge.H5_H6_H7_H9_of_OAI {K : Type u} [Field K]
    (hTr : OAI_rawLogPrice_transport K) (hDi : OAI_rawWireDistance_le_group_diagonal K)
    (hcat : OAI_catZero K) (hext : OAI_exists_complete_catZero_extension K)
    (hjc : OAI_joint_convexity K) (hplane : OAI_matrix_spectral_plane K)
    (hflat : OAI_flatDiagonalLaw_chart K) (hfr : OAI_binaryDiagonal_fraction K) :
    H_geod K ∧ H_cat K ∧ H_euclid K ∧ H_patch K
```

derives the named hypotheses `H_geod`, `H_cat`, `H_euclid` and `H_patch` of §2, unchanged, from eight premises that
restate, in this package's vocabulary, nine theorems of OpenAI's Lean library (github.com/openai/math, module
`OAI.LinearAlgebra.SpectralBooks`, read as text at commit `92b516ef8e2abf66c3db7aa31438d3010bc7956f`;
`OAI_binaryDiagonal_fraction` composes two of them).  Nothing of OpenAI's is imported, copied or built.

| hypothesis | Lean theorem | premises used |
|---|---|---|
| H5 `H_geod` | `H_geod_of_OAI` (`H_geod_embed_of_OAI`, `H_geod_convex_of_OAI`) | `exists_complete_catZero_extension`, `joint_convexity`, transport, wire distance |
| H6 `H_cat` | `H_cat_of_OAI` | `catZero`, transport, wire distance |
| H7 `H_euclid` | `H_euclid_of_OAI` | `matrix_spectral_plane`, `flatDiagonalLaw_chart`, `binaryDiagonal_fraction` |
| H9 `H_patch` | `H_patch_of_OAI` | `exists_complete_catZero_extension`, `flatDiagonalLaw_chart`, `binaryDiagonal_fraction`, transport, wire distance |

"Transport" and "wire distance" are `OAI_rawLogPrice_transport` and `OAI_rawWireDistance_le_group_diagonal`.

**What the bridge modules prove.**
* **Spectral points (B0).**  OpenAI's restriction is this package's `≤`, and OpenAI's block sum, zero and one are
  restriction-equivalent to `dsum`, `unit 0` and `unit 1`.  Hence OpenAI's spectral points, presented by their
  values on tensors, are the spectral points of this package on every nonempty party set, with the same values
  (`spectralPointEquiv`).
* **Spaces (B1, B2).**  A `SpectralSpace` gives OpenAI's `SpectralPlacementPrices` with the same prices on nonzero
  tensors (`toOAISpp`), and conversely on nonempty spaces (`toSpectralSpace`).
* **Geometry (G).**  OpenAI's geodesic spaces are this package's (`Geom.IsGeodesicSpace`), and OpenAI's CAT(0)
  spaces are CAT(0) and uniquely geodesic in this package's sense.
* **Lemmas proved rather than assumed** (they are theorems in OpenAI's library too): the price of the binary
  diagonal, joint convexity of diagonal prices from the fraction bound, CAT(0) for inner-product spaces, and the
  agreement of the two mean widths on finite nonempty sets.

**What remains textual.**
1. The faithfulness of the eight restatements, each matched to OpenAI's code by hand and checked in an independent
   statement audit and a delta audit, with no blocking finding.
2. The presentation step: OpenAI's spectral points are defined on the quotient `TensorClass` of tensors by mutual
   restriction, and are presented here by their values on tensors.  This is a bijection, because OpenAI's
   operations and order on `TensorClass` are induced from tensors and monotone maps are constant on classes;
   OpenAI's `TensorClass` semiring is not restated.

**Build and checks.**  Lean 4.35.0 and Mathlib v4.35.0 (`56a005855ea1`), as in `README.md` §2:
`lake build CapsetPaper.OAIBridge.H579`, then `lake env lean P2Check/AxAll.lean`.  Every listed declaration depends
only on `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`, `admit`, `axiom` or `native_decide`.
The root `CapsetPaper.lean` does not import the bridges, so the root build and the checks of version 2.3
(AllChecks 120/120 standard axioms, TypeCheck 100/100 AUDIT EXACT) apply unchanged.

**Not formalized (new in version 6) in package 2.4.**  Sections 7.5–7.7 of the paper (Lemma 7.3 to Remark
7.12), including Theorem 7.4 and Corollary 7.5.  Package 2.5 formalizes them except Remark 7.12 (§9).

## 9. Versions 7 and 8 (package 2.5)

Version 7 of the paper keeps every number of version 6 and adds Lemma 8.36 and Section 9.6 (Definition 9.11 to
Corollary 9.18, star patterns and Zhu's lower bounds).  Version 8 keeps every number of version 7 and adds
Section 8.8 (Lemma 8.37 to Theorem 8.48, odd clique decompositions); it also extends the census of Theorem 8.34
(Remark 8.35: 3 graphs on seven vertices left open, against 13 in version 7) and rewrites Appendix B.  **This
section uses the numbering of version 8 throughout.**

Package version 2.5 keeps every file of version 2.4 byte for byte, except `README.md` and this document.  It adds
75 Lean files outside `tools/` (§9.1) and six files in `tools/` (§9.7).  The root `CapsetPaper.lean`, `CapsetPaper/AllChecks.lean`,
`tools/axioms/TypeCheck.lean` and `tools/STATEMENT_HASHES.txt` are those of version 2.4, so the checks of §1
(AllChecks, TypeCheck 100/100 `AUDIT EXACT`) concern the root only; the added files have their own checks (§9.7).

Package 2.5 formalizes:
* Sections 7.5–7.7 (Lemma 7.3 to Proposition 7.11), new in version 6;
* Theorem 8.3, as Appendix C proves it: over infinite fields with no hypothesis, and over every field from H3.
  Appendix C (new in version 5) is formalized in part (§9.5);
* Section 8.6 (Lemma 8.16 to Corollary 8.30, new in versions 3–5) and the examples after Corollary 8.21, with
  Corollaries 8.29 and 8.30 as gap-preserving reductions;
* Lemmas 8.33 and 8.36 of Section 8.7;
* Section 8.8 (Lemma 8.37 to Theorem 8.48), new in version 8;
* Section 9.6 (Lemma 9.12 to Corollary 9.18), new in version 7.

It does not formalize Theorems 8.31 and 8.34 and Corollary 8.32, Lemmas C.21–C.24, the last sentence of
Corollary 8.39, two elementary asymptotic remarks (in Corollary 7.5 and Lemma C.16), the hardness results that
Corollaries 8.29 and 8.30 are combined with, or remarks and prose beyond those listed in §9.2 (§9.5).  Two cited
theorems enter as named hypotheses: the existence of large sets of Steiner triple systems, for the Johnson graphs
among the examples after Corollary 8.21, and Liu's bound, for the uniform bound in Remark 7.9 (§9.3).

### 9.1 Files

| path | content |
|---|---|
| `PartI/QH/` | Sections 7.5–7.7: `Const`, `QuadHeight`, `LiuAlt`, `BalancedGeo`, `Balanced`, `AsympAndM0`, `Cor77Corner`, `MatStab`; and `NoZhou`, the versions without H14 and the Part II instances (§9.3) |
| `PartII/Zhou/` | Appendix C and Theorem 8.3: `Basic`, `Entropy`, `Profile`, `Main` |
| `PartII/Colour/` | five new modules for Proposition 8.25 to Corollary 8.28: `ResistanceDefs`, `TwoTriangles`, `OmegaMono`, `SubcubicRes`, `ResistanceMain` (the modules of version 2.2 are unchanged) |
| `PartII/Clique/` | Lemma 8.16, Corollary 8.21, examples (a)–(d) after it, Proposition 8.22: `Defs`, `CoverRainbow`, `Families`, `Petersen` |
| `PartII/NegType/` | Theorem 8.18, Remark 8.19, Proposition 8.20: `Defs`, `NegType`, `HRainbow`, `Expander` |
| `PartII/Random/` | Proposition 8.17, Lemmas 8.33 and 8.36, `Theorem_Cubic_L_Bound`: `Defs`, `McDiarmid`, `SevenLemmas`, `CubicL`, `RandomGraph` |
| `PartII/LineHard/` | the remaining cases of example (c) after Corollary 8.21, Corollaries 8.29 and 8.30: `Defs`, `EulerPetersen`, `ClassTwo`, `Hardness` |
| `PartII/KsDecomp/` | Section 8.8, eleven modules; `HypSpace` is the hyperboloid model of real hyperbolic space, not a hypothesis |
| `PartIII/Stars/` | Section 9.6, thirteen modules |
| `V25/Tau.lean` | the closed theorems `*_tau` of §9.3 |
| `V25/All.lean` | imports the version 2.4 root, `PartI.Proof.All`, every added module and `V25/Tau.lean`; `lake build CapsetPaper.V25.All` builds these and all their dependencies (3,013 modules) and checks that the added modules coexist with version 2.4 (no name collisions); `OAIBridge/`, `AllChecks`, the `Check` modules and the check files outside `CapsetPaper/` are built or run separately (`README.md` §3) |
| `../AxiomsCheck/` (10 files), `../QHCheck/AxQH.lean`, `../ZhouCheck/AxZhou.lean`, `../ZhouCheck/AxNoZhou.lean` | `#print axioms`: 257 lines, 254 distinct declarations (`StarsAllAxioms.lean` repeats the three lines of `StarsAxioms.lean`) |
| `../P2Check/FindProofsV25.lean` | the finder `tools/axioms/FindProofs.lean` of version 2.4, run on the environment of `V25/All.lean`, with the 61 added statements in `extraStmts` |

* **Statements.**  The 61 added statements are `def … : Prop` in ten files: `PartII/Colour/ResistanceDefs.lean`,
  `PartII/{Clique,NegType,Random,LineHard,KsDecomp}/Defs.lean`, `PartII/KsDecomp/PtolemyJ73Defs.lean` and
  `PartIII/Stars/{Defs,ChainDefs,ZhuDefs}.lean`.  Their SHA-256 sums are in `tools/STATEMENT_HASHES_V25.txt`.
  Each docstring states the result and records the differences in form.  The docstrings of Sections 8.6, 8.7
  and 9.6 quote version 7, whose numbers version 8 keeps; for the one statement whose wording version 8 changes,
  Lemma 9.12, see §9.4.  The docstrings of Section 8.8 paraphrase the statements.
* **Results stated as theorems.**  `PartI/QH/` and `PartII/Zhou/` state their results directly as theorems, with
  docstrings that quote the paper; they have no separate statement definitions, no entry in a hash list and no
  exact-type check.
* **Numbering of Lean identifiers.**  The identifiers of Sections 7.5–7.7 (`thm74_balanced`, …, `prop711_stab`),
  8.6, 8.7 and 9.6 carry the numbers of version 7, which are those of version 8; `Shannon.Thm_9_13` is
  Theorem 9.13.  Several identifiers carry no number:
  * Section 8.8: `Lemma_Ks_*`, `Theorem_Ks_*`, `Corollary_Ks_*`, `Proposition_Ks_*` (key in §9.2).  The comments of
    `KsDecomp/StrictEquiv.lean`, `Johnson73.lean`, `TriangleFreeConverse.lean` and `GlueCAT0.lean`, and two
    docstrings of the statement file `KsDecomp/Defs.lean` ("Lemma 2.1", "Construction 3.3"), use the numbers
    of an earlier draft: 1.1–1.4 for Lemma 8.37 to Corollary 8.40, 2.1 for Lemma 8.41, 3.1 and 3.2 for
    Propositions 8.42 and 8.43, "Construction 3.3" for the construction in the proof of Theorem 8.44, and 3.4 for
    Theorem 8.44.  The comments of `KsDecomp/PtolemySixPt.lean` and `PtolemyJ73.lean` use the numbers 8.45–8.48;
  * the examples after Corollary 8.21, which the paper does not number: `Example_*`;
  * `Theorem_Cubic_L_Bound` (§9.4) and the in-text claims `Fact_subcubic_resistance` and `Shannon.Fact_zhuF_one`;
  * Appendix C: identifiers follow the labels (`thm_H14_main_infinite` is Theorem C.31); "H14" in them is the old
    name of Theorem 8.3.

### 9.2 Paper-to-Lean key

The hypotheses column lists the premises of the Lean statement, in the labels of §2.  Where the paper uses
Theorem 8.3, the Lean statement has the premise H14 (§9.3).

#### Part I, Sections 7.5–7.7 (namespace `PartI.QH`, files in `PartI/QH/`)

| paper | theorem | hypotheses | file |
|---|---|---|---|
| Lemma 7.3 | `quadratic_height` | H1 (k, k̄), H2, H3, H5, H6, H9, H10 (k̄) | `QuadHeight.lean` |
| equation (19) | `quadratic_height_asymp` | as Lemma 7.3 | `QuadHeight.lean` |
| Theorem 7.4 | `thm74_balanced`; `thm74_balanced_noZhou` | as Lemma 7.3, and H14; `_noZhou`: as Lemma 7.3 | `Balanced.lean`; `NoZhou.lean` |
| Corollary 7.5, upper bound | `cor75_oddcubic_upper`; `cor75_oddcubic_upper_noZhou` | as Theorem 7.4; `_noZhou`: as Lemma 7.3 | `Balanced.lean`; `NoZhou.lean` |
| Corollary 7.5, lower bound (Zhou's) | `cor75_oddcubic_lower` | H1, H4, H5, H6, H7, H11 | `Balanced.lean` |
| Corollary 7.5, both bounds | `cor75_oddcubic`; `cor75_oddcubic_noZhou` | as Theorem 7.4 (`_noZhou`: as Lemma 7.3); H4, H7, H11 for the lower bound | `Balanced.lean`; `NoZhou.lean` |
| Lemma 7.6 | `liu_alt_14` (`C_L = 14`); `liu_alt_explicit` (the explicit form used in Remark 7.9) | — | `LiuAlt.lean` |
| Corollary 7.7 | `cor77_eps` (`cor77_eps_upper`, `cor77_eps_lower`) | as Lemma 7.3 for the upper bound; H13 for the lower bound | `Cor77Corner.lean` |
| Proposition 7.8, first two bounds | `prop78_balanced`, `prop78_oddcubic`; `_noZhou` | as Theorem 7.4; `_noZhou`: as Lemma 7.3 | `AsympAndM0.lean`; `NoZhou.lean` |
| Proposition 7.8, third bound | `prop78_corner_exp` (finite `D`: `prop78_corner`) | as Lemma 7.3 | `Cor77Corner.lean` (`AsympAndM0.lean`) |
| Remark 7.9 | `rem79_m0_6279`, `rem79_uniform_2691`; `_noZhou` | as Theorem 7.4 (`_noZhou`: as Lemma 7.3); `rem79_uniform_2691` and its `_noZhou` form also `H_liu_odd_first` | `AsympAndM0.lean`; `NoZhou.lean` |
| Proposition 7.10 | `prop710_corner_in` (first assertion), `prop710_corner` | as Lemma 7.3; second assertion also `K` infinite, H4, H7, H8, H11 | `Cor77Corner.lean` |
| Proposition 7.11 | `prop711_stab` | as Lemma 7.3 | `MatStab.lean` |

* The constants of Lemma 7.3 are `mu0` and `g0` (`Const.lean`), with `mu0_bounds` and `g0_bounds`.
* The second assertion of Proposition 7.10 is the package's Proposition 1.1 (`PartI.Euclid.prop_1_1`).
* Remark 7.12 is not formalized.

#### Theorem 8.3 and Appendix C (namespace `PartII.Zhou`, files in `PartII/Zhou/`, unless noted)

| paper | Lean | file |
|---|---|---|
| Theorem 8.3, infinite fields | `zhou_infinite : [Infinite K] → H_zhou K`; also `zhou_KN_infinite` (`τ(K_N) ≤ N²/4`, `H_zhou_KN`) | `Main.lean` |
| Theorem 8.3, every field from H3 | `zhou_of_H_field : H_field K (AlgebraicClosure K) → H_zhou K`; also `zhou_KN_of_H_field` | `Main.lean` |
| Theorem 8.3, the statement `PartII.Theorem_8_3` (H14 over every field) | `PartI.QH.partII_theorem_8_3_of_H_field`, from H3 at every field | `PartI/QH/NoZhou.lean` |
| Definitions C.1, C.2 | `Tensor`, `SpectralPoint` (version 2.4); leg permutations `permTensor`, `comapPerm` | `Basic.lean` |
| Lemma C.3 (in part) | `unit_one_le`, `le_unit_zero_of_not_nonzero` (version 2.4), `linear_comb_le_tmul_unit` | `Basic.lean` |
| Lemma C.4 (in part) | `sp_eq_of_restrEq`, `sp_map_bigDsum`, `sp_map_unit_zero`, `sp_map_unit_one`, `sp_map_tpow`, `sp_one_le_of_nonzero`, `sp_map_bigTmul`, `comapPerm` | `Basic.lean` |
| Definition C.5, Lemma C.6 | `Tensor.wire`, `SpectralPoint.d`; `sp_d_nonneg`, `sp_d_le_one`, `sp_map_wire_eq_rpow`, `comapPerm_d` | `Basic.lean` |
| Lemma C.7 | `sum_d_ge_two` | `Basic.lean` |
| Definition C.8, Lemma C.9 | `weightZero`, `sp_weightZero_le` | `Basic.lean` |
| Definition C.10, Lemma C.11 (in part) | `polyDim`, `polyMul`; `polyMul_le_unit` | `Basic.lean` |
| Lemma C.12 | `polyMul_single_restrEq_wire`, `polyMul_comp_perm` | `Basic.lean` |
| Definition C.13, Proposition C.14 (in part) | `MatchedBlocks`; `separation_ineq` | `Entropy.lean` |
| Lemma C.16, Corollary C.17 | `log_factorial_bounds`, `card_wordType_mul_fact`, `log_card_wordType_bounds`; `shared_leg_entropy` | `Entropy.lean` |
| Definition C.18, Lemmas C.19, C.20 | `avgEdgeExp`, `profile`; `sum_perm_d_sep`; `profile_ge_one`, `profile_comp_perm`, `profile_single`, `profile_le_polyDim` | `Profile.lean` |
| Lemmas C.21–C.24 | none (§9.5) | — |
| Lemma C.25 (in part), Lemma C.26 | `two_block_entropy_bound`; `profile_concave` | `Profile.lean` |
| Lemma C.28 (in part), Lemma C.29 | `three_sector_entropy_bound`; `profile_tripling` | `Profile.lean` |
| Lemma C.30 | `diagonal_growth` (with `bernoulli_growth_step`) | `Profile.lean` |
| Theorem C.31 | `thm_H14_main_infinite` | `Profile.lean` |
| Definition C.32, Lemma C.33 (in part) | `Tensor.group` (version 2.4); `group_mono`, `group_tmul`, `group_dsum`, `group_unit`, `group_wire_ne`, `group_wire_eq`, `pullbackGroup`, `pullbackGroup_d` | `Main.lean` |
| Corollary C.34 | `cor_H14_quadratic_infinite` | `Main.lean` |
| Remark C.36 | `wire_map_eq`, `exists_algClosure_spectralPoint_same_d`, `thm_H14_main_of_H_field` | `Main.lean` |

#### Part II, Section 8.6 (namespace `PartII`)

| paper | statement | theorem | hypotheses | file |
|---|---|---|---|---|
| Lemma 8.16 | `Lemma_8_16` | `lemma_8_16` | — | `Clique/CoverRainbow.lean` |
| Proposition 8.17, the bounds without `τ` | `Proposition_8_17` | `proposition_8_17` | — | `Random/RandomGraph.lean` |
| Proposition 8.17, `τ` | `Proposition_8_17_tau` | `proposition_8_17_tau` | H14 | `V25/Tau.lean` |
| Theorem 8.18 | `Theorem_8_18` | `theorem_8_18` | — | `NegType/NegType.lean` |
| Remark 8.19, deterministic claims | `Remark_8_19` | `remark_8_19` | — (the expander bound assumes `τ(G) ≤ SDP(G)`, as the remark does) | `NegType/Expander.lean` |
| Proposition 8.20 | `Proposition_8_20` | `proposition_8_20` | — | `NegType/HRainbow.lean` |
| Corollary 8.21 | `Corollary_8_21` | `corollary_8_21` | — | `Clique/CoverRainbow.lean` |
| Corollary 8.21, `τ` | `Corollary_8_21_tau` | `corollary_8_21_tau` | H14; H13 for odd `s` | `V25/Tau.lean` |
| example (a): Paley graphs | `Example_Paley_sq`, `Example_Paley_sq_tau` | `example_paley_sq`, `example_paley_sq_tau` | —; H13, H14 | `Clique/Families.lean`, `V25/Tau.lean` |
| example (b): Latin square graphs | `Example_Latin`, `Example_Latin_tau` | `example_latin`, `example_latin_tau` | —; H14, H13 for odd `ℓ` | `Clique/Families.lean`, `V25/Tau.lean` |
| example (c): class one | `Example_Line_ClassOne`, `Example_Line_ClassOne_tau` | `example_line_classOne`, `example_line_classOne_tau` | —; H14, H13 for odd `r` | `Clique/Families.lean`, `V25/Tau.lean` |
| example (c): even `r` | `Example_Line_EvenEuler`, `Example_Line_EvenEuler_tau` | `example_line_evenEuler`, `example_line_evenEuler_tau` | —; H14 | `LineHard/EulerPetersen.lean`, `V25/Tau.lean` |
| example (c): `r ≡ 1 (mod 4)` | `Example_Line_Mod4_1`, `Example_Line_Mod4_1_tau` | `example_line_mod4_1`, `example_line_mod4_1_tau` | —; H13, H14 | `LineHard/EulerPetersen.lean`, `V25/Tau.lean` |
| example (c): `r ≡ 3 (mod 4)` | `Example_Line_Mod4_3`, `Example_Line_Mod4_3_tau` | `example_line_mod4_3`, `example_line_mod4_3_tau` | —; H13, H14 | `LineHard/EulerPetersen.lean`, `V25/Tau.lean` |
| example (c): class two, `r ≥ 4` | `Example_Line_ClassTwo`, `Example_Line_ClassTwo_tau` | `example_line_classTwo`, `example_line_classTwo_tau` | —; H14, H13 for odd `r` | `LineHard/ClassTwo.lean`, `V25/Tau.lean` |
| example (c): the converse for cubic `X`; Proposition 8.22: `L(Λ(P)) ≤ 64/3` | `Theorem_Cubic_L_Bound` | `theorem_cubic_L_bound` | — | `Random/CubicL.lean` |
| example (d): Johnson graphs `J(v,3)` | `Example_Johnson3`, `Example_Johnson3_tau` | `example_johnson3`, `example_johnson3_tau` | `HasLargeSetSTS` (§9.3); H14, H13 for odd `v − 2` | `Clique/Families.lean`, `V25/Tau.lean` |
| Proposition 8.22 | `Proposition_8_22` | `proposition_8_22` | — | `Clique/Petersen.lean` |
| Proposition 8.22, `τ` | `Proposition_8_22_tau` | `proposition_8_22_tau` | H1, H5, H6, H14 (upper bound); H13 (lower bound) | `V25/Tau.lean` |
| Proposition 8.25 | `Proposition_8_25` | `proposition_8_25` | — | `Colour/ResistanceMain.lean` |
| Proposition 8.25, `τ` | `Proposition_8_25_tau` | `proposition_8_25_tau` | H1, H5, H6, H14 | `V25/Tau.lean` |
| Lemma 8.26 | `Lemma_8_26` | `lemma_8_26` | — | `Colour/TwoTriangles.lean` |
| Proposition 8.27 | `Proposition_8_27` | `proposition_8_27` | — | `Colour/OmegaMono.lean` |
| before Corollary 8.28: [FMS18, Theorem 7(iii)] for subcubic graphs | `Fact_subcubic_resistance` | `fact_subcubic_resistance` | — | `Colour/ResistanceMain.lean` |
| Corollary 8.28 | `Corollary_8_28` | `corollary_8_28` | — | `Colour/ResistanceMain.lean` |
| Corollary 8.28, `τ` | `Corollary_8_28_tau` | `corollary_8_28_tau` | H1, H5, H6, H13, H14 | `V25/Tau.lean` |
| Corollary 8.29, the reduction | `Corollary_8_29_reduction` | `corollary_8_29_reduction` | — | `LineHard/Hardness.lean` |
| Corollary 8.29, `τ` | `Corollary_8_29_tau` | `corollary_8_29_tau` | H1, H5, H6, H13, H14 | `V25/Tau.lean` |
| Corollary 8.30, the reduction | `Corollary_8_30_reduction` | `corollary_8_30_reduction` | — | `LineHard/Hardness.lean` |
| Corollary 8.30, `τ` | `Corollary_8_30_tau` | `corollary_8_30_tau` | H1, H5, H6, H13, H14 | `V25/Tau.lean` |

* Statements: `Clique/Defs.lean` (8.16, 8.21, examples (a), (b), (d) and the class-one case of (c), 8.22),
  `Random/Defs.lean` (8.17, `Theorem_Cubic_L_Bound`), `NegType/Defs.lean` (8.18–8.20),
  `Colour/ResistanceDefs.lean` (8.25–8.28), `LineHard/Defs.lean` (the other cases of (c), 8.29, 8.30).
* Each `*_tau` theorem of `V25/Tau.lean` applies a theorem `*_tau_of` of the proof modules to the package's
  proofs `prop_8_2` and `prop_8_4` (§9.3).

#### Part II, Section 8.7 (namespace `PartII`)

| paper | statement | theorem | hypotheses | file |
|---|---|---|---|---|
| Lemma 8.33 | `Lemma_8_33` | `lemma_8_33` | — | `Random/SevenLemmas.lean` |
| Lemma 8.36 | `Lemma_8_36` | `lemma_8_36` | — | `Random/SevenLemmas.lean` |

Statements in `Random/Defs.lean`.  Theorems 8.31 and 8.34, Corollary 8.32 and Remark 8.35 are not formalized in
package 2.5 (package 2.6 formalizes the first three, Theorem 8.34 for the census of version 5, §10).

#### Part II, Section 8.8 (namespace `PartII`)

| paper | statement | theorem | hypotheses | file |
|---|---|---|---|---|
| Lemma 8.37 | `Lemma_Ks_StrictNegType` | `lemma_ks_strictNegType` | — | `KsDecomp/StrictEquiv.lean` |
| Theorem 8.38 | `Theorem_Ks_StrictNegType_Equiv` | `theorem_ks_strictNegType_equiv` | — | `KsDecomp/StrictEquiv.lean` |
| Corollary 8.39 | `Corollary_Ks_J73` | `corollary_ks_J73` | — | `KsDecomp/Johnson73.lean` |
| Corollary 8.40 | `Corollary_Ks_LineOdd` | `corollary_ks_lineOdd` | — | `KsDecomp/StrictEquiv.lean` |
| Lemma 8.41 (equality case as in §9.4) | `Lemma_Ks_TriangleFreeQuad` | `lemma_ks_triangleFreeQuad` | — | `KsDecomp/TriangleFreeConverse.lean` |
| Proposition 8.42 | `Proposition_Ks_CubicalCAT0` | `proposition_ks_cubicalCAT0` | — | `KsDecomp/TriangleFreeConverse.lean` |
| Proposition 8.43 | `Proposition_Ks_StarProd` | `proposition_ks_starProd` | — | `KsDecomp/TriangleFreeConverse.lean` |
| Theorem 8.44 | `Theorem_Ks_ConverseFailure` | `theorem_ks_converseFailure` | — | `KsDecomp/StrictEquiv.lean` |
| Lemma 8.45 | `Lemma_Ks_Mat33` | `lemma_ks_mat33` | — | `KsDecomp/PtolemySixPt.lean` |
| Lemma 8.46 | `Lemma_Ks_SixPtPtolemy` | `lemma_ks_sixPtPtolemy` | — | `KsDecomp/PtolemySixPt.lean` |
| Proposition 8.47 | `Proposition_Ks_LK6Rigidity` | `proposition_ks_LK6Rigidity` | — | `KsDecomp/PtolemyJ73.lean` |
| Theorem 8.48 (i) | `Theorem_Ks_J73Full` | `theorem_ks_J73Full` | — | `KsDecomp/PtolemyJ73.lean` |
| Theorem 8.48 (ii) | `Theorem_Ks_J73Full_tau` | `theorem_ks_J73Full_tau` | H1, H5, H6, H14 | `V25/Tau.lean` |

Statements in `KsDecomp/Defs.lean` (8.37–8.44) and `KsDecomp/PtolemyJ73Defs.lean` (8.45–8.48).

#### Part III, Section 9.6 (namespace `Shannon`)

| paper | statement | theorem | file |
|---|---|---|---|
| Lemma 9.12 | `Shannon.Lemma_9_12` | `Shannon.lemma_9_12` | `PartIII/Stars/Main.lean` |
| Theorem 9.13, with Table 7 | `Shannon.Thm_9_13` | `Shannon.thm_9_13` | `PartIII/Stars/Main.lean` |
| Remark 9.14 | `Shannon.Remark_9_14` | `Shannon.remark_9_14` | `PartIII/Stars/Main.lean` |
| Lemma 9.15 | `Shannon.Lemma_9_15` | `Shannon.lemma_9_15` | `PartIII/Stars/Chain.lean` |
| before Theorem 9.17: `f_n(1) = r_n` | `Shannon.Fact_zhuF_one` | `Shannon.fact_zhuF_one` | `PartIII/Stars/BinPart.lean` |
| Theorem 9.16 (Table 8 is checked by `b3335_isSkel`, `b3335_line`, `BaseSkels.lean`) | `Shannon.Thm_9_16` | `Shannon.thm_9_16` | `PartIII/Stars/ZhuMain.lean` |
| Theorem 9.17 (Table 9 is checked by `b33458_isSkel`, `b33458_line`, `BaseSkels.lean`) | `Shannon.Thm_9_17` | `Shannon.thm_9_17` | `PartIII/Stars/ZhuMain.lean` |
| Corollary 9.18 | `Shannon.Cor_9_18` | `Shannon.cor_9_18` | `PartIII/Stars/ZhuMain.lean` |

* No hypothesis.  Statements in `PartIII/Stars/Defs.lean` (9.12–9.14), `ChainDefs.lean` (9.15) and
  `ZhuDefs.lean` (the in-text claim, 9.16–9.18).
* Definition 9.11 is `Pattern`, `Compatible` (`PartIII/Stars/Defs.lean`); Table 7 is `starTable`, `starFamily`;
  Tables 8 and 9 are in `PartIII/Stars/BaseSkels.lean`.
* The small cases of Corollary 9.18 are `Shannon.theta_cbar3`, `Shannon.theta_cbar5` (`Θ(C̄₅) = √5`, Lovász) and
  `Shannon.theta_cbar7_ge` (`PartIII/Stars/SmallTheta.lean`).

### 9.3 Hypotheses

* **Theorem 8.3 and H14.**  Every Lean statement that uses Theorem 8.3 takes `H_zhou K` (H14) as a premise:
  the statements of §1 that list H14, and in §9.2 Theorem 7.4, Corollary 7.5, Proposition 7.8, Remark 7.9 and the
  statements on `τ`.  Version 8 states them with H3 in its place (or with no hypothesis over infinite fields).
  The Lean statements reach this form only through the Lean proof of Theorem 8.3:
  * `PartII.Zhou.zhou_of_H_field` derives H14 from H3 at the same field, and `PartII.Zhou.zhou_infinite` proves
    H14 over every infinite field;
  * `PartI.QH.partII_elim_H_zhou` turns `∀ K, H_zhou K → P K` into `∀ K, H_field K (AlgebraicClosure K) → P K`;
  * `PartI/QH/NoZhou.lean` writes this out for Theorem 7.4, Corollary 7.5, Proposition 7.8 and Remark 7.9 (the
    theorems `*_noZhou`), for `PartII.Theorem_8_3` (`partII_theorem_8_3_of_H_field`), for Theorem C
    (`partII_theoremC_noZhou`) and for Proposition 8.4 (`partII_prop_8_4_noZhou`, which also gives
    `τ(G) ≤ κ_m(G)` over infinite fields with no hypothesis).  The last two take the statements `PartII.TheoremC`
    and `PartII.Proposition_8_4` as premises, which the package's `theoremC` and `prop_8_4` prove.

  For the other statements the substitution is not written out; it is a direct use of `zhou_of_H_field`.
  `PartII.Theorem_8_3` is H14 over every field, so it has no theorem without hypothesis: over finite fields the
  paper too assumes H3.
* **H15** is unchanged: where the paper uses box certificates for the three disconnected graphs of Corollary 8.7,
  Lean takes the special case of [WCLG26, Corollary 21] stated as `H_wclg` (H15), in `PartII.TheoremC` and in
  Corollary 8.7 for these graphs (§7).  (Package 2.6 proves H15, §10.3.)
* **Two cited theorems enter as new named hypotheses**, in addition to those of §2:
  `PartI.QH.H_liu_odd_first` and `PartII.HasLargeSetSTS`.  No theorem of §9.2 other than those named below uses
  them.
* **`PartI.QH.H_liu_odd_first`** (named hypothesis, `PartI/QH/AsympAndM0.lean`): Liu's first bound for odd
  cubical formats, `σ_{2m+1}(K) ≤ m + 3/7` for every `m ≥ 1` ([Liu26, Theorem 4.1]).  The uniform bound of
  Remark 7.9 (`rem79_uniform_2691`, `rem79_uniform_2691_noZhou`) takes it as a premise (used for `1 ≤ m < 6279`;
  the premise itself is stated for every `m ≥ 1`); no other theorem uses it.  The paper notes, after Theorem 7.4,
  that Liu's bound holds under the hypotheses of Theorem 7.4; Lean does not prove this.
* **`PartII.HasLargeSetSTS`** (named hypothesis, `PartII/Clique/Defs.lean`): the existence of a large set of
  Steiner triple systems of order `v` [Lu83, Lu84, Teirlinck91].  The Johnson graphs among the examples after
  Corollary 8.21 (example (d), `Example_Johnson3`, `Example_Johnson3_tau`) take it as a premise, with `4 ≤ v`.
  The paper cites these papers for the existence when `v ≡ 1, 3 (mod 6)` and `v ≥ 9`; that theorem is not
  formalized.
* **Premises `Proposition_8_2`, `Proposition_8_4`.**  The theorems `*_tau_of` take the statements
  `PartII.Proposition_8_2` and/or `PartII.Proposition_8_4` as premises, so that their modules do not import the box
  certificates of Part II.  `V25/Tau.lean` applies them to the package's proofs `prop_8_2` and `prop_8_4` and gives
  the 16 closed theorems `*_tau`; their premises are those of the table.
* No computational hypothesis is added.  The finite checks of the added results are checked by the kernel with
  `decide` (§9.7).

### 9.4 Differences in form

The conventions of §3 apply.  In addition:
* **Docstrings of hashed files** are not updated, since their hashes are fixed.  Those of version 2.4 predate
  package 2.5: for example the docstrings of `H_zhou` (`Hyp/PartII.lean`) and of `PartII.Theorem_8_3`
  (`PartII/Statements.lean`) still say "over any field" and that Theorem 8.3 is assumed, not proved.  Those of
  `PartIII/Stars/Defs.lean` quote version 7 (the "cube labelling" of Definition 9.11, and Lemma 9.12 without the
  hypotheses of version 8).  Those of `KsDecomp/Defs.lean` use draft numbers (§9.1).

**Part I, Sections 7.5–7.7.**
* **Lemma 7.3:** the sites are `x 0, x 1, x 2 : Y` (the paper's `x_1, x_2, x_3`); a Hadamard spectral space is a
  `SpectralSpace k Y` with `IsHadamard Y`; `p` is a point of `geodSeg (x 0) (x 1)` nearest to `x 2`.  H1 is
  used at `k` and at `k̄`, H3 as `H_field k k̄`, and H10 at `k̄`, as in Theorems A and B (§3).  Equation (19) needs
  `R₁, R₂ > 0`.  `μ₀` and `g₀ = 1 − μ₀²` are defined exactly; their decimals are brackets:
  `0.59476 < μ₀ < 0.59477` and `0.64624 < g₀ < 0.64627` (`mu0_bounds`, `g0_bounds`), where the paper prints
  `g₀ = 0.64625…`.
* **Theorem 7.4:** the constants `δ₀`, `C` are existential; `K = 1/2 − δ`; the bound is stated for
  `log₂ U_K(n)/W` (`formatSup`, `formatWeight`, `balance`) and for every tensor of the format.  The remark after
  Theorem 7.4 (all `0 < δ ≤ 1/2`, with `C′`) is not formalized.
* **Corollary 7.5:** `m₀` is existential (the proof takes `500000`; Remark 7.9 gives `6279`).  "Hence
  `σ_{2m+1} = m + Θ(1/m)`" is read as the two bounds.
* **Lemma 7.6:** stated for three sites `A, B, x` of a CAT(0) space with `1/2 ≤ D = d(A,B) ≤ 1`,
  `d(A,x), d(B,x) ≤ D`, and the quadratic mass inequality for these three sites.  The paper's hypotheses (sites at
  distance at most 1, `A, B` attaining the diameter, the inequality for all weights) imply these premises.
* **Corollary 7.7:** `e(ε)` is `worstExpEps K ε`, the infimum of the `e` such that for every `δ > 0` and all large
  `D` every tensor with local ranks at most `D, D, D^ε` has `R̃(T) ≤ D^{e+δ}`.
* **Proposition 7.8:** the terms `O(δ^{1/4})`, `O(m^{−1/4})` and `O(ε^{1/2})` are `C δ^{1/4}`, `C m^{−1/4}` and
  `C √ε` with existential `C`, for `δ ≤ δ₀`, `m ≥ m₀` and `ε ≤ ε₀`.
* **Remark 7.9:** its two claims are formalized; the computation that its text describes is in the proofs.
* **Proposition 7.10:** the first assertion for `0 ≤ a ≤ 1`, the second for `0 < a, b ≤ 1`; "`1 − a = Θ(b²)`" is read
  as the two assertions.
* **Proposition 7.11:** `M(T)` is `maxFlatRank T`, the largest flattening rank over sets of parties, and
  `T ⊗ E_q` is `stabTensor T q`, on the parties `Fin k ⊕ Fin 2`.

**Theorem 8.3 and Appendix C.**
* **Theorem 8.3** is `H_zhou K` (`C(d_F) ≤ 1 ∧ 1 = δ_F(V)`, §3); `τ(K_N) ≤ N²/4` (`H_zhou_KN`) is also proved, with
  the package's proof of Strassen's duality.
* **Lemma C.7 and Theorem C.31** sum over ordered pairs: `2 ≤ ∑_{i,j} p_{ij}` and `∑_{i,j} p_{ij} ≤ n²/2`.
* **Corollary C.34** holds for every finite `V`, including `|V| ≤ 1`.
* **Remark C.36:** the extension is `L = AlgebraicClosure K`, as in H3; "any infinite extension would do" is not
  formalized.
* **Partial coverage** (§9.5): Lemmas C.21–C.24 have no Lean counterpart; Lemma C.11, Proposition C.14 and Lemmas
  C.25 and C.28 are formalized in the parts that the proof of Theorem C.31 uses, and Lemma C.33 in the parts that
  the proof of Corollary C.34 uses.

**Part II, Section 8.6.**
* **Proposition 8.17:** `G(n,p)` is the finite product space `EdgePair n → Bool` with independent Bernoulli(`p`)
  edges (`erProb n p`); "with probability tending to 1" is a limit along `Filter.atTop`; the event includes
  `0 < |E|`.  Convergence in probability is read as: for every `η > 0`, `|τ/|E| − 1/2| ≤ η` and
  `|τ/maxcut − 1| ≤ 2η` with probability tending to 1.
* **Theorem 8.18:** `λ_min(G)` is `adjMinEig G`; the regular identity is stated for `r ≥ 1`.
* **Remark 8.19:** only its deterministic claims and those of the paragraph after Theorem 8.18 (§9.5).
* **Proposition 8.20:** an `H`-rainbow decomposition (`IsHRainbowDecomp`) is a family of injective homomorphisms
  `H →g G` whose edge sets partition `E(G)`, with `φ : G →g H` restricting to an automorphism of `H` on each; `t`
  is the size of the index type.
* **Corollary 8.21:** two conjuncts (a `K_s`-rainbow decomposition gives a common balanced profile; a common
  balanced profile gives the five equalities); the cliques are `IsCliquePartition G T s`; `t = 0` is included.
* **Examples (a)–(d) after Corollary 8.21:**
  * (a): every finite field of order `r²` with `r ≥ 3` odd; `paleyGraph` is defined symmetrically; the value of
    `maxcut(P_q)` is included;
  * (b): `h ≥ 1`, `ℓ ≥ 2`, a net `IsNet`;
  * (c): class one is `X.lineGraph.Colorable r`, with `|W| ≥ 1`; the even case is `4 ∣ r` or every component with an
    even number of edges; the factors are `IsDFactor`; for class two, Lean proves for every `r ≥ 4` the existence of
    a nonempty `r`-regular graph of class two with the five values (the proof uses the graphs named in the paper);
  * (d): `J(v,3)` is `johnson3 v`, with `v ≥ 4` and the named hypothesis `HasLargeSetSTS v` as premises (§9.3).
* **`Theorem_Cubic_L_Bound`** (no paper number): for every cubic graph `X` of class two on `n` vertices,
  `r(X) ≥ 2` and `L(Λ(X)) ≤ (3n+2)²/(4(n+2))`; hence the converse in example (c) (`L(Λ(X)) = 9n/4` only if `X` is
  3-edge-colourable) and `L(Λ(P)) = 64/3`.  The paper checks `L(Λ(P)) = 64/3` by computer (Proposition 8.22); Lean
  proves it.  The bound is `9n/4 − L(Λ(X)) ≥ (3n−2)/(2(n+2))`; after Corollary 8.28 the paper reports the reverse
  inequality for some snarks, by computer search, which is not formalized.
* **Proposition 8.22:** `Proposition_8_22` states `κ_P(Λ(P)) < 45/2`, `κ_m(Λ(P)) = 45/2` and `64/3 ≤ L(Λ(P))`; the
  upper bound `L(Λ(P)) ≤ 64/3` is in `Theorem_Cubic_L_Bound`.
* **Lemma 8.26:** `δ_Q = 9/4 − sQ d Q`; `σ` is a bijection between the subtypes `↥Q₁ → ↥Q₀` with
  `d(y, σ y) < d(y, z)` for every other `z ∈ Q₀`.
* **Proposition 8.27:** `β(G)` is `betaTri T`.
* **Corollary 8.28:** `r(X)` is `edgeResistance X`; `n = 0` is included.
* **Corollary 8.29:** Lean starts from a loopless multigraph `H′` with `m ≥ 1` edges, the discretized instance.
  `octaGadget H′` has a partition into `t = 9m` triangles with `β = minMonoEdges H′`.  Lean proves completeness
  (`H′` 3-colourable gives `κ_P = 9t/4`) and soundness (more than `(1/17 − 9ε)m` monochromatic edges under every
  3-colouring gives `κ_P < 9t/4 − 10⁻⁶(1/153 − ε)t`, for `0 < ε < 1/153`), and the same for `τ`.
* **Corollary 8.30:** for every `δ > 0` and `c = 10⁻⁶δ`: completeness, and soundness when every map
  `E(X) → Fin 3` leaves at least `δn` vertices whose three edges do not get three colours (`badStarCount`); the
  same for `τ`.

**Part II, Section 8.7.**
* **Lemma 8.33:** `T` nonempty; `w` symmetric and nonnegative on `E(G)`; the three classes of pseudometrics are
  three conjuncts; the vertex set of `Q` is `Option {v // v ∉ T}`.

**Part II, Section 8.8.**
* **Lemma 8.37:** Hilbert spaces are real inner product spaces, completeness not required; `ℍ^N` is `HypSpace N`,
  `N ≥ 1`; real trees are `Geom.IsRTree`; strict negative type is `IsStrictNegType` (finite subsets, signed weights
  of sum 0).
* **Theorem 8.38:** part (1) states equal fibre sizes `|K_a ∩ f⁻¹(p)|` for all cliques, which is equality of the
  pushforward uniform measures; `κ_tree`, `κ_Hilb`, `κ_ℍ` are `kappaTree`, `kappaHilb`, `kappaHyp` (`ℍ^N`, `N ≥ 2`,
  as in the paper); conditions (v) and (vi) are `HasConstOrderedProfile`, `HasConstBalanced3Profile`; `t ≥ 1` is
  `T.Nonempty`; the six-way equivalence is a chain of five equivalences.
* **Corollary 8.39:** adds `L(J(7,3)) < 525/4`.  Its last sentence ("In particular, the strictness hypothesis …
  cannot be weakened to ordinary negative type") is not formalized (§9.5).
* **Corollary 8.40:** `m_i ≤ (s−1)/2` is written `2 m_i < s`.
* **Lemma 8.41:** the equality clause states that some probability vector attains the bound whenever `X` has a
  vertex of degree `s`; that the uniform distribution on the star attains it is in the proof, not in the statement.
* **Proposition 8.42:** part (1) states that **some** CAT(0) space `(Y, d)` contains points `p(w)` with distances
  `2r` on edges and `r√2` on non-edges; it does **not** state that `(K_H, d_{K_H})` itself is CAT(0).  The proof
  builds `Y` by repeated Reshetnyak gluing of compact CAT(0) spaces.  This is all that the proof of part (2) uses,
  as Appendix B says.  (The module docstring of `KsDecomp/Defs.lean` calls it "the CAT(0) cubical complex
  `K_H`"; the statement asserts only some CAT(0) space.)  Part (2) states `κ(Λ(X)) = κ_P(Λ(X)) = s²t/4`; the
  configuration with `r = s/(4(s−1))` is in the proof.
* **Proposition 8.43:** the product is `WithLp 2 (W → metricStar s r)` with `r = s/(2√6(s−1))`; the statement
  includes that it is CAT(0) and a nonzero configuration in it with `C(d) = 1` and edge sum `s²t/4`.
* **Theorem 8.44:** the existence of a graph on `Fin t_s`, `t_s = noOddKFactorOrder s = 5as+1`; the explicit graph is
  built in the proof (`exists_noOddKFactorGraph`).
* **Lemma 8.45:** `M` is `mat33MaxLine E`, `W₁(E)` is `mat33W1 E`.
* **Lemma 8.46:** the index set is `Fin 3 ⊕ Fin 3`; the bijection is an `Equiv.Perm (Fin 3)`.
* **Proposition 8.47:** the metric quotient is `Quotient (pseudoEquiv d hd)`; equal pushforward measures are stated
  as equal fibre sizes over the six stars, each 1 or 2, with `3 ≤ |Q| ≤ 5`.
* **Theorem 8.48:** part (i) adds `648/5 ≤ L(J(7,3))`, from an explicit 3-colouring.

**Part III, Section 9.6.**
* **Definition 9.11:** `q = 2n+1` with `n ≥ 1`; a pattern is a word in `Option (ZMod q)` (`none` is a star); a family
  is a `Finset`.
* **Lemma 9.12:** Lean proves the statement of version 7: for every pairwise compatible family, the recursion; if
  some `c_j` with `j < d` is positive, existence and uniqueness of the positive root; and `r ≤ Θ(C̄_q)` for every
  positive root.  Version 8 assumes that the family is nonempty and that each member has fewer than `d` stars,
  which gives some positive `c_j`, so its statement follows.
* **Theorem 9.13:** includes the claims of its proof (the 42 patterns of Table 7 are distinct and pairwise
  compatible, `(c₀, …, c₅) = (37, 0, 3, 2, 0, 0)`, the recursion, uniqueness of the root); the decimals are brackets:
  `2.006351805699389 < r₉ < 2.006351805699390` and `2.00517 ≤ 65^{1/6} < 2.00518`.
* **Remark 9.14:** its mathematical claims, with the margins read as rounding to two significant digits.
* **Lemma 9.15:** coordinates indexed by any finite type, the family by any type; part (b) assumes `n_j ≥ 2`.
* **In-text claim** before Theorem 9.17: `f_n(1) = r_n` for `n ≥ 1`, where `r_n` (`zhuR`) counts the partitions of
  `2(n−1)` into powers of two.
* **Theorems 9.16 and 9.17:** include the recursions of their proofs and the uniqueness of the positive roots;
  Zhu's decimals and the roots are given by brackets (width `10⁻¹⁴` for the roots of Theorem 9.16); Theorem 9.17 also
  states `4 + f_n(8) ≤ r_n`.
* **Corollary 9.18:** `n ≥ 1` in the first claim.

### 9.5 Not formalized

* **Section 8.7:** Theorems 8.31 and 8.34 and Corollary 8.32 (computer-assisted); their certificates are checked
  only by the programs in the paper's ancillary files.  Remark 8.35.  (Package 2.6 formalizes Theorems 8.31 and
  8.34 and Corollary 8.32, Theorem 8.34 for the census of version 5, §10.)
* **Corollary 8.39, last sentence:** "In particular, the strictness hypothesis in Theorem 8.38 cannot be weakened
  to ordinary negative type."  Lean states `SDP(J(7,3)) = κ_m(J(7,3)) = 525/4` and the strict inequalities, but
  not that a pseudometric of negative type attains `525/4` (Theorem 8.18 gives only the upper bound).
* **Two elementary asymptotic remarks:** in Corollary 7.5, `m²/√(m² − 1/4) = m + 1/(8m) + O(m⁻³)`; in Lemma C.16,
  "In particular `N⁻¹ ln M_N → H(θ)`", which follows from `log_card_wordType_bounds` but is not stated.
* **Corollaries 8.29 and 8.30:** only the gap-preserving reductions (§9.4).  The hardness results they are combined
  with ([AOTW14, Theorem 1.1], [Petrank94, Theorem 5.4]), the passage from weighted instances to the multigraph
  `H′`, and the model of computation are not formalized.
* **Appendix C, in part:**
  * Lemma C.3: part (a) only as `⟨1⟩ ≤ T` for nonzero `T` (`unit_one_le`) and `X ≤ ⟨0⟩` for `X` not nonzero
    (`le_unit_zero_of_not_nonzero`, the converse direction of "`S ≤ 0` ⇒ `S = 0`"), not "`T` simple ⇒
    `T ∼ ⟨1⟩`"; parts (b) and (c), on subspaces and internal direct sums, have no direct counterpart in the
    package's coordinate model of tensors; part (d) (`linear_comb_le_tmul_unit`);
  * Lemma C.4: parts (a) and (d), and of (b) only `1 ≤ φ(T)` for `T ≠ 0` (`sp_one_le_of_nonzero`), not
    `φ(T) ≤ rk(T)`; not part (c);
  * Lemmas C.21–C.24 (change of basis, monomial structure, adapted bases) have no Lean counterpart; Lean replaces
    them by direct coordinate computations inside `two_block_entropy_bound`;
  * Lemma C.11: only `C_n(a) ≤ ⟨D(a)⟩` over infinite fields (`polyMul_le_unit`), not `rk(C_n(a)) = D(a)` nor the
    case `|K| ≥ D(a)` of finite fields;
  * Proposition C.14: only part (c) (`separation_ineq`); parts (a) and (b) are proved inside its proof, (b) only in
    the direction used;
  * Lemmas C.25 and C.28: only the restrictions that the proof of Theorem C.31 uses, not the stated isomorphisms
    and equivalences;
  * Lemma C.33: part (a) only as monotonicity of grouping (`group_mono`), part (e) only for `m = 2`
    (`group_wire_ne`, `group_wire_eq`);
  * Remarks C.15, C.27 and C.35.
* **Remarks and prose:** Remark 7.12; the remark after Theorem 7.4; in Remark 8.19, the bounds involving
  `α_GW`, the statements on random graphs, the existence of Ramanujan graphs and the conditions (i)–(iv); the
  discussions after Propositions 8.22 and 8.25 and after Corollary 8.28 (including the snark computations); the
  further example after the examples of Corollary 8.21 (complete multipartite graphs); in example (c), the sentence
  that the cases include the line graphs of all regular bipartite graphs, among them the rook's graphs, and
  `Λ(K_ℓ)` for even `ℓ ≥ 4`; the NP-completeness remark (Holyer); in Section 9.6, the heuristic paragraph between
  Lemma 9.12 and Theorem 9.13, the caption of Table 7, the report of tracker values and the remark on the
  undercount `j 2^{j−1}` in Remark 9.14, the paragraph after Lemma 9.15 on the correspondence between skeletons
  and pattern families (proved only as the auxiliary `skel_family_sum`, `PartIII/Stars/Correspond.lean`), and
  the remark that the result is independent of the order of the expansions; the new prose of Section 10.
* **Cited theorems taken as named hypotheses** (§9.3): the existence of large sets of Steiner triple systems
  [Lu83, Lu84, Teirlinck91], for example (d) after Corollary 8.21, and Liu's bound [Liu26, Theorem 4.1], for the
  uniform bound in Remark 7.9.
* **Census certificates.**  The folder `certificates/` is that of package 2.3 (§7): its `census7/` holds the census
  of version 5 (59 graphs with box certificates, 27 left open).  The census of version 8 (83 graphs with box
  certificates, 3 left open) is in the paper's ancillary files, not in this package.  In package 2.5 Lean checks
  neither; package 2.6 checks the certificates of version 5 (§10).

### 9.6 Classical results proved in the added modules

* Zhou's quadratic mass inequality and `τ(K_N) ≤ N²/4` over infinite fields (Theorem 8.3, `PartII/Zhou/`).
* The CAT(0) variance inequality (`PartI.QH.cat0_variance`).
* [FMS18, Theorem 7(iii)]: vertex resistance equals resistance for subcubic graphs (`PartII/Colour/SubcubicRes.lean`).
* McDiarmid's bounded-differences inequality on finite Bernoulli product spaces (`PartII/Random/McDiarmid.lean`).
* The finite form of Schoenberg's embedding (`PartII/NegType/NegType.lean`).
* The decomposition of an even graph into closed trails and Petersen's 2-factor theorem
  (`PartII/LineHard/EulerPetersen.lean`).
* Reshetnyak's gluing theorem for compact CAT(0) spaces glued along isometric closed convex subsets
  (`PartII/KsDecomp/GlueCAT0.lean`); strict negative type of Hilbert spaces, real trees and real hyperbolic spaces
  (Lemma 8.37).
* Lovász's `Θ(C̄₅) = √5` (`Shannon.theta_cbar5`, `PartIII/Stars/SmallTheta.lean`).

### 9.7 Build and checks

Lean 4.35.0 and Mathlib v4.35.0 (`56a005855ea1`), as in `README.md` §2.  The commands are in `README.md` §3.
* **Build.**  `lake build CapsetPaper.V25.All` builds the version 2.4 root, `PartI.Proof.All`, every module added
  in 2.5 and `V25/Tau.lean`, with all their dependencies: 3,013 modules.  `V25/Tau.lean` imports
  `PartII/Prop82.lean` and `PartII/Prop84.lean`, and hence the box certificates of Part II.  `OAIBridge/`,
  `AllChecks`, the `Check` modules and the check files outside `CapsetPaper/` are built or run by the other
  commands of `README.md` §3.
* **Clean build.**  A clean build compiled 3,046 modules, one `lean` process per file, with no error: every Lean
  file of the package except `V25/All.lean`, `tools/axioms/TypeCheckV25.lean` and the two version 2.4 tool scripts
  `tools/axioms/FindProofs.lean` and `tools/b45/export_b45.lean`, plus an unshipped module with the same imports
  as `V25/All.lean` (and an earlier form of `P2Check/FindProofsV25.lean` that imported it).  `V25/All.lean`, the
  final `P2Check/FindProofsV25.lean` and `tools/axioms/TypeCheckV25.lean` were then compiled on top of it, also
  with no error.
* **Axioms.**  The 13 check files of §9.1 contain 257 `#print axioms` lines.  All of them
  report only `propext`, `Classical.choice` and `Quot.sound`, or a subset of these (nine declarations depend on no
  axiom).  The 257
  lines include the unconditional theorem of each of the 61 added statements, every public theorem of
  `PartII/Zhou/`, and the theorems of `PartI/QH/` listed in `QHCheck/AxQH.lean` and `ZhouCheck/AxNoZhou.lean`.
* **Exact types.**  `tools/axioms/TypeCheckV25.lean`, generated by `tools/axioms/gen_typecheck_v25.py` from the
  output `tools/axioms/find_proofs_v25.out` of `P2Check/FindProofsV25.lean` (both files ship in the package),
  checks for each added statement that its unconditional theorem has exactly its type: all 61 report
  `AUDIT EXACT`.  In the same build the version 2.4 checks give 100 of 100 `AUDIT EXACT`
  (`tools/axioms/TypeCheck.lean`) and 120 of 120 standard lines (`CapsetPaper/AllChecks.lean`).
* **Tool files added** (six): `tools/STATEMENT_HASHES_V25.txt`, `tools/check_statements_v25.sh`,
  `tools/check_forbidden_v25.sh`, `tools/axioms/gen_typecheck_v25.py`, and the generated
  `tools/axioms/find_proofs_v25.out` and `tools/axioms/TypeCheckV25.lean`.
* **Statements and forbidden constructs.**  `tools/check_statements_v25.sh` checks the files of
  `tools/STATEMENT_HASHES.txt` and `tools/STATEMENT_HASHES_V25.txt`; `tools/check_forbidden_v25.sh` checks every
  Lean folder of the package, including `P2Check/`, `AxiomsCheck/`, `QHCheck/`, `ZhouCheck/` and `tools/`, for the
  constructs of `tools/check_forbidden.sh` and also `sorryAx`, `unsafe`, `opaque` declarations,
  `set_option debug`, `@[csimp]`, `run_cmd` and `addDecl`.  It reports `no forbidden constructs in 3049 files`:
  there is no `sorry`, `admit`, `axiom` declaration or `native_decide`.
* **Kernel-checked finite data** (by `decide`): Tables 7–9 of Section 9.6 and the cosets used for
  `Θ(C̄₇) ≥ 35^{1/5}` in Corollary 9.18; for Proposition 8.22, that the Petersen graph is not 3-edge-colourable, an
  integer `LDLᵀ` certificate for `κ_m(Λ(P)) = 45/2` and a colouring with `L ≥ 64/3`; for Corollary 8.39, a rank-14
  projection and a unit-propagation refutation; for Theorem 8.48, the colouring with `L(J(7,3)) ≥ 648/5`.

## 10. Package 2.6

Package version 2.6 is a software release.  The paper is unchanged: it is version 8, and this section uses its
numbering.  Package 2.6 keeps every file of version 2.5 byte for byte, except `README.md` and this document, and adds
the files of §10.1.  It formalizes:
* Theorem 8.31, without hypotheses, including its computer-assisted part;
* Corollary 8.32, with its statement on `τ`;
* a proof of H15 (`H_wclg`) from H1, H5, H6, H13 and H14, so that Theorem C and Corollary 8.7 no longer need H15;
* Theorem 8.34 **for the census of version 5 of the paper** (§10.4): part (i) for its 752 graphs, part (ii) for the
  59 graphs with box certificates of version 5, and part (iii) for 826 graphs.

**Relation to Appendix B.**  Appendix B of version 8 says that Theorems 8.31 and 8.34 and Corollary 8.32 are not
formalized, that their certificates are checked only by the programs in the ancillary files, and that Lean takes a
special case of [WCLG26, Corollary 21] as a named hypothesis for three disconnected graphs.  Package 2.6 goes beyond
that description: Theorem 8.31 and Corollary 8.32 are formalized in full, Theorem 8.34 in the form of version 5, and
H15 is proved.  For package 2.6 this section is authoritative where it differs from Appendix B or from §§1–9.

### 10.1 Files

| path | content |
|---|---|
| `PartII/OddCycle/` | Theorem 8.31, Corollary 8.32 and the proof of H15; 29 modules: `Defs` (statements), `WindowCert`, `Region`, `Regions`, `Localize`, `Cycle`, `Frame`, `Windows`, `SmallCases`, `CaseI`, `CaseII`, `K3K2`, `Theorem831`, `Corollary832`, `H15`, `Main`, and 13 certificate modules in `Certs/` |
| `PartII/Seven/` | Theorem 8.34; 11 hand-written modules (`Basic`, `PartI`, `BoxBasic`, `WBox`, `WBoxC`, `WAssemble`, `Main`, `Full`, `Cover`, `Subadd`, `SubaddBasic`) and 1,795 generated modules, which ship with the package (§10.6) |
| `V26/Closed.lean` | the closed theorems of §10.3 and the statements `TheoremC_noH15`, `Corollary_8_7_noH15` |
| `V26/All.lean` | imports `V25/All.lean`, every hand-written module added in 2.6 and `V26/Closed.lean`; `lake build CapsetPaper.V26.All` builds these and all their dependencies, generated modules included, and checks that the added modules coexist with versions 2.4 and 2.5 (no name collisions); `OAIBridge/`, `AllChecks`, the `Check` modules and the check files outside `CapsetPaper/` are built or run separately (`README.md` §3) |
| `../AxiomsCheck/` | five new files: `OddCycleAxioms`, `IntegrationShape`, `SevenAxioms`, `SevenIntegrationShape`, `V26ClosedAxioms` (41 `#print axioms` lines, 38 distinct declarations) |
| `../P2Check/FindProofsV26.lean` | the finder of version 2.4, run on the environment of `V26/All.lean`, with the 10 statements added in 2.6 after the marker "statements added in package version 2.6" |
| `../data/` | the data of the census of version 5: a byte-identical copy of 392 of the 403 files of `certificates/census7/` (all except its README, its `SHA256SUMS`, its checkers and their recorded outputs, but with `box/r53_verify.py`, which the generator imports; `certificates/census7/SHA256SUMS` covers the same bytes) |
| `../gen/` | `run_gen.py`, `gen_box7.py`, `gen_box_lib.py`: the generators of the 1,795 modules (§10.6); `FULL`: the targets of the dependency list that `run_gen.py` writes |
| `../GENERATED.sha256` | SHA-256 of the 1,795 generated modules |
| `../tools/` | `STATEMENT_HASHES_V26.txt`, `check_statements_v26.sh`, `axioms/gen_typecheck_v26.py`, and the files it reads and writes, `axioms/find_proofs_v26.out` and `axioms/TypeCheckV26.lean` (both ship, as in 2.5) |

* **Statements.**  The 10 statements added in 2.6 are `def … : Prop` in `PartII/OddCycle/Defs.lean` (Theorem 8.31,
  Corollary 8.32, the proof of H15), `PartII/Seven/Main.lean` and `PartII/Seven/Full.lean` (Theorem 8.34), and
  `V26/Closed.lean` (`TheoremC_noH15`, `Corollary_8_7_noH15`).  Theorem 8.34 uses the census graphs and index lists
  of the generated `PartII/Seven/Census.lean`.  The SHA-256 sums of these five files are in
  `tools/STATEMENT_HASHES_V26.txt`; that of `Census.lean` is also in `GENERATED.sha256`.
* **Numbering.**  The identifiers carry the numbers of version 8 (`Theorem_8_31`, `Corollary_8_32`,
  `Seven.Theorem_8_34_i`, …).  The statement docstrings of Theorem 8.34 cite the paper's label but not the version of
  the census; the census is that of version 5 (§10.4).  Some docstrings are true only of the census of version 5
  ("all graphs" of part (iii) in `Seven/Full.lean` and the 59 graphs of part (ii) and the 27 open graphs in
  `Seven/Census.lean`, both hashed, and those of `Seven/Cover.lean`); in version 8, part (ii) has 83 graphs, part (iii) 850 and Remark 8.35
  lists 3.
* **Generators not in the package.**  The certificate modules of `PartII/OddCycle/Certs/`, `Regions.lean`,
  `SmallCases.lean` and `K3K2.lean` were generated from the paper's ancillary data (`graphs/thmG/`, `graphs/disc3/`) by
  scripts that are not part of the package; the docstrings of `Regions.lean` and `SmallCases.lean` name them.  The kernel checks every certificate in them.

### 10.2 Paper-to-Lean key

| paper | statement | theorem | hypotheses | file |
|---|---|---|---|---|
| Theorem 8.31 | `PartII.Theorem_8_31` | `PartII.theorem_8_31` | — | `PartII/OddCycle/Main.lean` |
| Corollary 8.32, the values of `L`, `κ`, `κ_P` (from its proof) | `PartII.Corollary_8_32` | `PartII.corollary_8_32` | — | `V26/Closed.lean` |
| Corollary 8.32 | `PartII.Corollary_8_32_tau` | `PartII.corollary_8_32_tau` | H1, H5, H6, H13, H14 | `V26/Closed.lean` |
| H15 (no paper number) | `PartII.Theorem_H15_Discharge` | `PartII.theorem_H15_discharge` | H1, H5, H6, H13, H14 | `V26/Closed.lean` |
| Theorem C without H15 | `PartII.TheoremC_noH15` | `PartII.theoremC_noH15` | H1, H5, H6, H13, H14 | `V26/Closed.lean` |
| Corollary 8.7 without H15 | `PartII.Corollary_8_7_noH15` | `PartII.corollary_8_7_noH15` | H1, H5, H6, H13, H14 | `V26/Closed.lean` |
| Theorem 8.34 (i), census of version 5 | `PartII.Seven.Theorem_8_34_i` | `PartII.Seven.theorem_8_34_i` | — | `PartII/Seven/Main.lean` |
| Theorem 8.34 (ii), census of version 5 | `PartII.Seven.Theorem_8_34_ii` | `PartII.Seven.theorem_8_34_ii` | — | `PartII/Seven/Main.lean` |
| Theorem 8.34 (iii), census of version 5 | `PartII.Seven.Theorem_8_34_iii` | `PartII.Seven.theorem_8_34_iii` | H1, H5, H6, H13, H14 | `V26/Closed.lean` |
| — without the three graphs of `subaddIdx` | `PartII.Seven.Theorem_8_34_iii_partial` | `PartII.Seven.theorem_8_34_iii_partial` | H1, H5, H6, H13, H14 | `V26/Closed.lean` |

* **Statements:** `PartII/OddCycle/Defs.lean` (the first four), `V26/Closed.lean` (the two without H15),
  `PartII/Seven/Main.lean` (8.34 (i), (ii) and the partial (iii)), `PartII/Seven/Full.lean` (8.34 (iii)).
* **Theorems taking package results as arguments.**  `corollary_8_32_of`, `corollary_8_32_tau_of`,
  `theorem_H15_discharge_of`, `Seven.theorem_8_34_iii_of` and `Seven.theorem_8_34_iii_partial_of` take
  Propositions 8.2 and 8.4 and the two facts `L ≤ κ` (graphs with an edge) and `κ ≤ κ_P` as arguments, so that their
  modules do not import the box certificates of Part II.  `V26/Closed.lean` applies them to the package's proofs
  `prop_8_2`, `prop_8_4`, `Colour.L_le_kappa` and `Colour.kappa_le_kappaP`.  `TheoremC_noH15` and
  `Corollary_8_7_noH15` are proved from `theoremC`, `corollary_8_7` and `theorem_H15_discharge`.
* **Side checks, not used by the proofs:** `PartII.Seven.census_cover` and `census_counts` (the partition of the
  census, `PartII/Seven/Cover.lean`).
* **Further results used in the proofs:** `PartII.Seven.tau_le_add` (subadditivity of `τ` over edge partitions, over
  every field, `PartII/Seven/Subadd.lean`); `PartII.OddCycle.k3k2_ptolemaic_bound` (the case `K₃ ⊔ K₂` of
  Theorem 8.31, `PartII/OddCycle/K3K2.lean`).

### 10.3 Hypotheses

* **H15 is proved.**  `theorem_H15_discharge` derives `H_wclg K` (H15) from `H_calc K`, `H_geod K`, `H_cat K`,
  `H_rect K` and `H_zhou K` (H1, H5, H6, H13, H14), through Theorem 8.31 and Corollary 8.32.  `TheoremC_noH15` and
  `Corollary_8_7_noH15` are the statements `PartII.TheoremC` and `PartII.Corollary_8_7` without the premise H15.  So
  the substitution of [WCLG26, Corollary 21] for the box certificates of the three disconnected graphs of
  Corollary 8.7 (§§7, 9.3) is no longer needed: in package 2.6 Theorem C and Corollary 8.7 hold with the hypotheses
  of the paper, H14 standing in for H3 as in every statement that uses Theorem 8.3 (§9.3).  The statements
  `PartII.TheoremC` and `PartII.Corollary_8_7` themselves are unchanged and still take H15.
* **H14.**  The statements on `τ` of §10.2 take `H_zhou K` (H14) where version 8 lists H3, as in §9.3; Theorem 8.3
  is proved in package 2.5.
* **Theorem 8.34 (iii)** assumes H1, H5, H6, H13 and H14 for every graph, as the paper's part (iii) does, with H14
  in place of H3.
* Theorems 8.31, 8.34 (i), (ii) and the values of `L`, `κ`, `κ_P` in Corollary 8.32 take no hypothesis.  No named
  hypothesis and no computational hypothesis is added.

### 10.4 Differences in form

**Theorem 8.31.**
* "Contains an odd cycle" is the existence of a closed walk `c` with `c.IsCycle` and odd length.  `L_N` is
  `oddCycleBound N = N − 1 + 1/(4(N − 2))`, with `N` the number of edges.
* The first claim is stated for every Ptolemaic pseudometric (`IsPseudometric`, `IsPtolemaic`), the second is
  `kappaP G ≤ L_N`.
* "Unless `G` is `K₃ ⊔ K₂` with isolated vertices" is `¬ Nonempty (G.induce (nonIsolated G) ≃g graphK3K2)`, the
  encoding used by `IsWCLGCase` (§3).  "Ptolemy's inequality holds on the quadruples that contain one longest edge" is
  `IsLongestEdgePtolemaic G d`: a pseudometric with some longest edge `uv` such that the three Ptolemy inequalities
  hold on `{u, v, x, y}` for all `x, y`.
* The proof differs from the written proof without changing the statement: it uses any odd cycle (through the
  longest edge in Case I), not a shortest one; it handles every triangle through the longest edge, and `K₃`, with one
  hand-written leaf certified for every `N ≥ 3`, and does not use Theorem 8.6; and it uses 103 of the 105 transcribed
  leaves (two windows are checked but not needed).

**Corollary 8.32.**
* `Corollary_8_32` states `L = κ = κ_P = L_N` under the degree-2 condition with no hypothesis; the paper states the
  chain only with `τ`, and the values of `L`, `κ` and `κ_P` follow from its proof.
* `Corollary_8_32_tau` is the paper's statement with H14 for H3.  A vertex `c` of degree 2 with `G − c` bipartite is
  `(G.neighborFinset v).card = 2` and `(G.induce {x | x ≠ v}).Colorable 2`.

**Theorem 8.34.**
* **The census is that of version 5.**  `Seven.g7 k` is graph `G7.k` of `data/r42_certificates.json`, with its edge
  list generated into `Seven/Census.lean`; the index lists `metricIdx` (752 graphs), `boxIdx` (59), `cbar7Idx`
  (`G7.816`), `subaddIdx` (3), `degTwoIdx` (11) and `openIdx` (27) are the classes of `data/census7_partition.json`,
  the partition of version 5.
  * Part (i) covers the same 752 graphs as version 8.
  * Part (ii) covers the 59 graphs of version 5 (`boxCatIdx = [30, 40, 145, 382]` for the four with CAT(0)
    configurations).  Version 8 lists 83 graphs; the 24 graphs added in versions 7 and 8 are not formalized (§10.5).
  * Part (iii) covers 826 graphs: those of (i) and (ii), `G7.816`, `G7.27`, `G7.225`, `G7.768` and the eleven graphs
    of Corollary 8.32.  Version 8 covers 850.
* `census_cover` and `census_counts` check by kernel `decide` that every `k < 853` lies in one of the six lists and
  that their lengths are 752, 59, 1, 3, 11 and 27, which sum to 853; that each graph is listed exactly once is a
  counting consequence, not a single Lean statement.
* That the 853 graphs are connected, pairwise non-isomorphic, and all the connected graphs on seven vertices is
  checked by the ancillary verifier, not in Lean.
* "`G` is one of the graphs" is read up to isomorphism: `Nonempty (G ≃g g7 k)` for a graph on any finite `V : Type`.
* In part (ii) the certificates bound the edge sum by the constant `L(G)` of the certificate file, and a map attaining
  that value shows that it is at most `L(G)`; `L(Q, w_Q) = L(G)` for the false-twin quotients is not needed.  The
  16 graphs certified through a quotient use a lift (`WBox.twin_lift`, `WBox.cat_twin_lift`) that treats all classes
  of false twins at once; it does not use `Lemma_8_33`.
* For `G7.27`, `G7.225` and `G7.768` the proof bounds `κ_P` of each part of the edge partition on all seven vertices
  and uses `tau_le_add`; it needs neither Theorem 8.6 (ii) nor the invariance of `τ` under isolated vertices.
* `Theorem_8_34_iii_partial` is part (iii) without the three graphs of `subaddIdx`.

### 10.5 Not formalized

The list of §9.5 applies, except that Theorems 8.31 and 8.34 and Corollary 8.32 are now formalized, Theorem 8.34 in
the form of version 5.  In addition:
* **Theorem 8.34, versions 7 and 8.**  The 24 graphs added to part (ii) in versions 7 and 8, some of whose certificates
  use frames with extra vertices, delegated leaves or three-point rows, and hence the corresponding 24 graphs of
  part (iii).  In Lean, `openIdx` still lists the 27 graphs left open in version 5.
* **Remark 8.35** and the census itself (§10.4).
* **Generated modules.**  The generators are Python programs; the modules they write are checked by the kernel, and
  `GENERATED.sha256` ties them to the recorded build (§10.6).

### 10.6 Generated modules and data

* **Theorem 8.34.**  The 1,795 generated modules under `PartII/Seven/` ship with the package, like the generated
  certificate modules of Part II of earlier versions; `GENERATED.sha256` lists their SHA-256 sums.
  `python3 -B gen/run_gen.py .` (with `gen/gen_box7.py` and `gen/gen_box_lib.py`, standard library only) writes them
  from `data/`.  Running it is a reproduction check, not a step of the build: `README.md` §3 regenerates them in a
  copy of the package without them and compares the result with `GENERATED.sha256`.  `run_gen.py` also writes a
  dependency list `DEPS.txt` at the root of the tree it runs in, which the package does not use.  The build of
  version 2.6 regenerated all 1,795 modules, and they matched `GENERATED.sha256` byte for byte.  The modules are:
  * `Census.lean`: the 853 edge lists and the index lists;
  * `IdCerts0.lean` … `IdCerts11.lean`, `AllCerts.lean`: the 752 identity certificates of part (i);
  * `Box7/…` (1,775 modules) and `PartIIU.lean`, `PartIIW.lean`, `PartIIC.lean`: the box certificates of part (ii),
    386 trees with 17,168 leaves (43 graphs directly, 12 through a false-twin quotient with Ptolemaic rows, 4 through a
    quotient with the CAT(0) rows);
  * `DegTwo.lean`, `Subadd7.lean`, `CBar7.lean`: the data of part (iii) for the eleven graphs of Corollary 8.32, for
    `G7.27`, `G7.225`, `G7.768`, and for `G7.816 = C̄₇` (which uses the package's box certificates of `C̄₇`).
* **Theorem 8.31.**  105 leaf certificates transcribed from 12 certificate files of the paper's ancillary data
  (`graphs/thmG/`, also in `certificates/thmG/` of this package), one hand-written leaf (`Certs/Tri.lean`), and 88
  region certificates (87 in `Regions.lean`, one in `Certs/Tri.lean`).  The case `K₃ ⊔ K₂` uses the three box files of
  `graphs/disc3/` for that graph, checked with the package's box checker.
* Every certificate is checked by the kernel (`decide`, `decide +kernel`); there is no `native_decide`.

### 10.7 Build and checks

Lean 4.35.0 and Mathlib v4.35.0 (`56a005855ea1`), as in `README.md` §2.  The commands are in `README.md` §3.
* **Build.**  `lake build CapsetPaper.V26.All` builds the closure of version 2.5 (`V25/All.lean`) and every module
  added in 2.6.  A clean build of all 4,890 modules, one `lean` process per file with at most 48 in parallel, covered
  every Lean file of the package except the two version 2.4 tool scripts (`tools/axioms/FindProofs.lean`,
  `tools/b45/export_b45.lean`) and `tools/axioms/TypeCheckV26.lean`:
  all 4,890 compiled without error, in three passes on a shared machine (with at most 48, then 32, then 10 processes in
  parallel; eleven modules stopped by an out-of-memory kill in the first pass were compiled again), in about 5 h 9 min of
  wall-clock time in total and about 83 core-hours of CPU time, with 17.8 GiB for the largest module.
* **Axioms.**  The five new check files contain 41 `#print axioms` lines (38 distinct declarations:
  `theorem_8_31`, `Seven.theorem_8_34_i` and `Seven.theorem_8_34_ii` appear twice).
  All 41 report only `propext`, `Classical.choice` and `Quot.sound`, or a subset (one declaration depends on no axiom).  The
  checks of versions 2.4 and 2.5 give
  the same results as before: AllChecks 120 of 120 standard, TypeCheck 100 of 100 and TypeCheckV25 61 of 61 `AUDIT EXACT`,
  and all 257 lines of the version 2.5 axiom files standard (in all, 298 `#print axioms` lines in the check files, all
  standard).
* **Exact types.**  `tools/axioms/TypeCheckV26.lean`, generated by `tools/axioms/gen_typecheck_v26.py` from the
  output of `P2Check/FindProofsV26.lean`, checks for each of the 10 added statements that its unconditional theorem
  has exactly its type: all 10 report `AUDIT EXACT`.  For `Theorem_8_31` the check names
  `OddCycle.oddCycle_bound_main`, the first unconditional proof in alphabetical order; `theorem_8_31` is defined as it,
  with the same type.
* **Statement files.**  `tools/check_statements_v26.sh` checks the 33 files of `tools/STATEMENT_HASHES.txt`, the 10 of
  `tools/STATEMENT_HASHES_V25.txt` and the 5 of `tools/STATEMENT_HASHES_V26.txt`:
  `statement files unchanged (48)`.
* **Forbidden constructs.**  `tools/check_forbidden_v25.sh` already covers every Lean folder of package 2.6 (the new
  folders `data/` and `gen/` contain no Lean file): `no forbidden constructs in 4893 files`.  There is no `sorry`, `admit`, `axiom`
  declaration or `native_decide`.
