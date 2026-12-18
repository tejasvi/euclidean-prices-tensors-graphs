# Formalization inventory: *Euclidean prices for tensors and graphs* (v2–v6)

This document lists what the Lean 4 development proves, in the numbering of version 2 of the
paper.  Version 3 keeps every number of version 2 and adds material that is not formalized (§5).
Version 4 keeps every number of version 3 and adds Theorem 8.23, Corollary 8.24 and Proposition 8.25;
the first two are formalized (§1, §6), the third is not.
Version 5 keeps every number of version 4.  It adds results that are not formalized, proves Theorem 8.3
(the hypothesis H14) on paper, and replaces H15 by certificates; the Lean code is that of package
version 2.2 (§7).
Version 6 keeps every theorem-like number of version 5 and adds results that are not formalized; package
version 2.4 adds Lean bridges that derive H5, H6, H7 and H9 from restated theorems of OpenAI's Lean library (§8).
The document lists:
1. the paper-to-Lean key;
2. the named hypotheses;
3. every difference in form between a Lean statement and the paper's;
4. what is not formalized;
5. the additions of version 3, which are not formalized;
6. the additions of version 4: Theorem 8.23 and Corollary 8.24 are formalized, the rest is not;
7. the changes of version 5;
8. the changes of version 6: the bridges for H5, H6, H7 and H9.

Building and checking are described in `README.md`.  Lean names are given relative to the
namespace `CapsetPaper`, and file paths relative to `CapsetPaper/`.

## 1. Paper-to-Lean key

Each statement is a `def … : Prop` in a statement file, frozen before the proofs; its SHA-256 is in
`tools/STATEMENT_HASHES.txt`.  A theorem proves it with exactly that type.  This is checked by
`tools/axioms/TypeCheck.lean`: all 100 statements with a theorem, including the two added in
version 2 and the six added in version 4, report `AUDIT EXACT`; the 101st statement, Theorem 8.3, is H14 (version 5 proves it on paper, in Appendix C; in Lean it remains a named hypothesis, §7).  The hypotheses column lists the premises of the statement: the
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
| Theorem C | `PartII.TheoremC` | `theoremC` | H1, H5, H6, H13–H15 | `PartII/TheoremC.lean` |
| Proposition 8.2 | `PartII.Proposition_8_2` | `prop_8_2` | H13 | `PartII/Prop82.lean` |
| Theorem 8.3 | `PartII.Theorem_8_3` | assumed: it is H14 (`∀ K, H_zhou K`) | H14 | — |
| Proposition 8.4 | `PartII.Proposition_8_4` | `prop_8_4` | H1, H5, H6, H14 | `PartII/Prop84.lean` |
| Lemma 8.5 | `PartII.Lemma_8_5` | `PartII.lemma_8_5` | — | `PartII/Lemma85.lean` |
| Theorem 8.6 (i) | `PartII.Theorem_8_6_i` | `PartII.theorem_8_6_i` | — | `PartII/Theorem86CAT.lean` |
| Theorem 8.6 (ii) | `PartII.Theorem_8_6_ii` | `theorem_8_6_ii` | H1, H5, H6, H13, H14 | `PartII/Theorem86ii.lean` |
| Corollary 8.7 | `PartII.Corollary_8_7` | `corollary_8_7` | H1, H5, H6, H13, H14; H15 for three graphs | `PartII/Cor87.lean` |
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
| H14 | Zhou's quadratic mass inequality | [Zhou26, Lemma 5.1]; paper Theorem 8.3, proved in Appendix C of version 5 (not formalized) | `H_zhou K`: `C(d_F) ≤ 1 ∧ 1 = δ_F(V)` for every spectral point `F` on a finite `V` (`τ(K_N) ≤ N²/4` is `H_zhou_KN`, used by no formalized statement) |
| H15 | Odd cycles with attached bipartite graphs | [WCLG26, Cor 21]; version 5 replaces it by certificates (§7) | `H_wclg K`: for `G` an odd cycle with attached bipartite subgraphs as in the paper and a cycle vertex meeting no attached edge, `τ(G) = L(G) = ω(|E| − 2, 1, 1)` |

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

* **Theorem 8.3** is H14 over every field. It is assumed, not proved.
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

* **Remarks other than Remark 9.8**, which is formalized:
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
* **Theorem 8.3**, which is H14 and assumed by design.

## 5. Version 3 additions (not formalized)

Version 3 of the paper adds the following, none of which is formalized in this package:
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

Not formalized: Proposition 8.25 (the uniform gap `10⁻⁶`), the remark after Theorem 8.23, the
paragraphs after Corollary 8.24 and Proposition 8.25 (including the NP-completeness remark, which
cites Holyer), and the rewritten prose of §8.6 and §10.2.  The finite checks quoted at the end of
Section 8.6 are in the ancillary directory `graphs/colour/`.

## 7. Version 5

Version 5 of the paper keeps every number of version 4, so the key of §1 is unchanged.  The Lean
statements, proofs and checks are those of package version 2.2; package version 2.3 changes only this
document and `README.md`.  Version 5 changes the paper in four ways that bear on this inventory.
* **Theorem 8.3 (H14) is proved on paper.**  Appendix C of version 5 proves Zhou's quadratic mass
  inequality and the bound `τ(K_N) ≤ N²/4`: over infinite fields without hypothesis, and over every
  field assuming H3.  The proof is not formalized.  In Lean, Theorem 8.3 remains the named hypothesis
  `H_zhou` (H14), and every Lean statement that uses it takes `H_zhou` where the version 5 statement
  lists H3.  Otherwise the hypothesis lists of the statements are those of the paper.
* **H15 is replaced by certificates.**  Version 5 proves Corollary 8.7 for `K₃ ⊔ K₂`, `K₃ ⊔ P₃` and
  `paw ⊔ K₂` with exact box certificates (ancillary directory `graphs/disc3/`, also in `certificates/disc3/` of this package) instead of
  [WCLG26, Cor 21].  The certificates are not checked in Lean; the Lean statements of Theorem C
  (`PartII.TheoremC`, for every graph) and of Corollary 8.7 (for the three graphs) still take `H_wclg`
  (H15).
* **Sources of H4 and H9.**  Version 5 cites [E, Thm 3.1(2)] for H4, states `|J| ≥ 2` and integer
  `h` (as `H_star` does: `h : ℕ`, `1 ≤ h`; the statement is vacuous for `|J| ≤ 1`), and cites [A, Thm 4.2]
  for H9.  `H_star` and `H_patch` are unchanged.
* **Docstrings.**  The statement docstrings quote version 4 of the paper ("Paper (verbatim)"); where
  version 5 changed a statement only by replacing H14 with H3 or by the source of H4/H9, the docstring
  shows the version 4 wording.

Not formalized (new in version 5): Lemma 8.26, Proposition 8.27, Corollaries 8.28–8.30 (resistance and
hardness), Section 8.7 (Theorem 8.31, Corollary 8.32, Lemma 8.33, Theorem 8.34, Remark 8.35) and
Appendix C.  Their computations are in the ancillary directories `graphs/colour/`, `graphs/thmG/`,
`graphs/census7/` and `graphs/disc3/`, with their own checkers; the last three are also in the folder
`certificates/` of this package, as data that Lean does not check.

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

**Not formalized (new in version 6).**  Sections 7.5–7.7 of the paper (Lemma 7.3 to Remark 7.12), including
Theorem 7.4 and Corollary 7.5.
