**VERDICT: NO ERROR FOUND** (no error or gap in the proof of Theorem A or in Corollary B's dependence statement;
five presentation issues P1–P5 below, of which P1 is a wrong displayed λ in an illustrative section).

# AUDIT_R39 — adversarial audit of `R39_odd_cycles.md` (odd cycles, τ(C_{2m+1}) = 2m + 1/(4(2m−1)))

Theorem A (all m ≥ 2) holds as stated, with the stated status: elementary reductions plus a finite exact
computation. Corollary B's dependence statement is honest. I found **no fatal error and no gap**. There are five
presentation issues; the only substantive one is a wrong anchor order in a displayed certificate (§3.3, P1).

Date: 2026-11-29. Scope: R39 §0–§8 and the data `r39_certs.json`, `r39_certs_alt.json`, `r39_small_m{2,3}_certs.json`.
Background read: R37 (H, normalization, far lemma, bounds), R7 §4 (L of odd cycles), GRAPH_TENSORS (definition of
L and ω), R1 §4 (C(d)). The brief mentions a `README.md` with the label definitions in the project root; there is
none, so I used the label definitions in the R39 header.

Method:
- Every check below was written from scratch in exact rational/integer arithmetic. The audit scripts read only the
  JSON files and the definitions in the write-up; no `r39_*` code was imported or copied.
- I read `r39_verify.py` only after my own verifier was finished, to compare.
- No existing file was modified. All scripts and outputs are in the auditor's working folder.

---

## 1. Issues found

| # | severity | location in R39 | issue | suggested fix |
|---|---|---|---|---|
| P1 | presentation (wrong display, verified data correct) | §3.3, display certificate of case A: "anchors ℓ = 2m−4 and 2m−5, i.e. λ = (1, 2, 1, 1, 2, 1; 2m−4, 2m−5)/(4m−1)" | For **y\* odd** the verified certificate (`r39_certs_alt.json`, case A) has M₀ = 4, i.e. **ℓ₀ = 2m−5, ℓ₁ = 2m−4**. Read in the natural order (ℓ₀, ℓ₁), the display has the anchors swapped. With ℓ₀ = 2m−4 (M₀ = 3), λ is **not on face(y\*)**: the class of 0 is {0, b, e}, of mass 2m−4+2+2 = 2m ≠ 2m−1. The listed κ = 1/7 multipliers then give a vertex value −2/7 at m = 4 (`av_lemma32_output.txt`). For y\* even (case A2, M₀ = 3) the order (2m−4, 2m−5) is correct. Lemma 3.2 is unaffected: at κ = 0 only M₀ + M₁ = 7 enters. | Write "ℓ₀ = 2m−5, ℓ₁ = 2m−4 for y\* odd (M₀ = 4: the class of 0 contains b, e); ℓ₀ = 2m−4, ℓ₁ = 2m−5 for y\* even", or state the order convention explicitly. |
| P2 | presentation (label) | §2.5, "Fake (dip) families [proved]" | The paragraph is a sketch. The configuration and the "optimal shape" are not pinned down. "F ≤ 0 for every window λ" and "equality only for λ on the dip face" are asserted, not proved. It is **not used** in the proof (it only motivates the candidate λ's), so Theorem A is unaffected. The argument itself is sound (my reconstruction: at the optimal tripod the defect lies on the bisector; every window point sits at one of the three cluster points; so for every λ on {0,1} ∪ W, 2Lλᵀdλ ≤ L·C(3 clusters) = the localized edge sum, with equality iff the cluster masses maximize). | Relabel as an explanation (or [num]). Alternatively, state it as a lemma with the three-line proof above. |
| P3 | presentation (scope) | §0 table, Corollary B: "for **every m ≥ 1** (m = 1 is the triangle)"; §7: "for every m ≥ 2 (m = 1: …)" | Theorem A is stated and proved for m ≥ 2 only. For m = 1 the upper bound τ(K₃) ≤ 9/4 does not come from Theorem A: it comes from R1 Thm 2 at n = 3 plus R7 Theorem T, since every 3-point metric is a tree metric. The lower bound is (T) via the grouping {0},{1},{2}. The two sections are mildly inconsistent. | In §0, write "m ≥ 2 (and m = 1, τ(K₃) = 9/4, by R7 Thm T / [N])". |
| P4 | verifier hygiene (no effect on validity) | `r39_verify.py`, `verify_leaf`: `assert str(mn) == c['min'] or True` | The assertion is vacuous, so the author's verifier never compares the stored minima (last column of Table 3.1) with the recomputed ones. They are correct: this audit recomputes all 28 endpoint minima exactly, and all match, including R2b's 1/2 and 9771252/35874265. | Drop "or True". |
| P5 | presentation (nits) | §1, §2.4, §7 | (a) §1, Normalization: "if d₀₁ = 0 everything is 0". Only the cycle edges are 0 (01 is longest); that is all that is needed. (b) §2.4: "multilinear … (no σ_xδ_x terms; R37 §2.5)". R37 §2.5 concerns Ψ = Πτ·P(1/τ, δ). Here P itself is multilinear in (σ, δ), because every bound is affine in each point's (r_x, s_x) and bilinear only across distinct points. This audit verified it for every certificate. (c) §7, Remark 1: "nothing about points outside the window". The far edges use the max-edge bound d_e ≤ d₀₁, which involves points outside the window (it is part of the normalization). (d) §7, Remark 2: "14 configurations of 8 points" should read "14 cases (boxes) on 8 points". | Rephrase as indicated. |

No issue affects Theorem A, Propositions 3.1 and 4.1, Lemmas 2.1, 2.2 and 3.2, the coverage argument, or
Corollary B.

---

## 2. Independent verification

### 2.1 Hand checks of §1–§2 and §3.4 (all correct)

- **Normalization.** Rotate x ↦ x − i so that the (H)-edge {i, i+1} becomes 01 with i ↦ 0; no reflection is
  needed. If d₀₁ = 0, all cycle edges are 0 (01 is longest), and the claim is trivial. Otherwise scale to
  d₀₁ = 1; both sides are 1-homogeneous and (H) is scale-invariant. Then 1 − d_e ≥ 0 for every cycle edge.
- **Far lemma.** Uniform λ on {0, 1, x} gives 2λᵀDλ = (4/9)(1 + σ_x) ≥ 4/3 when σ_x ≥ 2. Then
  Σ_E d ≤ n ≤ (4/3)L_m ≤ L_m·C(d). The arithmetic n ≤ (4/3)L_m is equivalent to 3 ≤ 2m + 1/(2m−1), which is true
  for all m ≥ 1, with equality only at m = 1. In the near region (σ_x < 2 for all inner x) every window point has
  σ_x ∈ [1, 2] (σ_x ≥ 1 is the triangle inequality on {0, 1, x}) and |δ_x| ≤ 1. So the box bounds are implied
  by the hypotheses.
- **(2.2).** 4Lu² = 4·(4m−1)²/(4(2m−1))·1/(4m−1)² = 1/(2m−1) = κ. Hence K₀₁ = κ(1/κ − M₀)(1/κ − M₁) =
  1/κ − M₀ − M₁ + κM₀M₁, K₀ₓ = (1 − κM₀)ℓ_x, K₁ₓ = (1 − κM₁)ℓ_x, K_xy = κℓ_xℓ_y. Also Σλ = 1, and λ ∈ Δ iff
  M₀, M₁ ≤ 2m − 1 (given ℓ_W ≥ 0).
- **c₀ and Lemma 2.1.**
  - Σ_E d = 1 + Σ_local d_e + Σ_far d_e, with #far = 2m − n_int − n_coord, and each far edge is ≤ 1. With
    2m = 1/κ + 1 this gives K₀₁ − 1 − n_out = n_int + n_coord − 2 − M₀ − M₁ + κM₀M₁ = c₀. Local edges 12 and 2m0
    enter as −s₂ and −r_{2m}, i.e. as e₁₂ = 1 and e₀,₂ₘ = 1.
  - In fact Φ_λ = F + Σ_far(1 − d_e) is an identity.
  - When an interior window contains 2 (or 2m), the edge 12 (or 2m0) is far: d₁₂ = s₂ is then a coordinate, but
    (1 − s₂) is still a valid max-edge slack. F is the same polynomial in canonical window coordinates as at the
    canonical position. Declaring the edge local instead would only add (1 − s₂) ≥ 0.
  - End windows: n_int = 4, n_coord = 2. The left window {2..6, 2m} has no internal edge besides 23, 34, 45, 56,
    because 6 and 2m are not adjacent for m ≥ 4. The right window {2, 2m−4..2m} likewise, because 2 and 2m−4 are
    not adjacent.
- **Coverage (§2.3).** Proof for every m ≥ 4:
  - Positions 1..2m+1 have s₁ = +, s_{2m+1} = −. So y\* = min{y : s_{y+1} = −} exists and lies in {1..2m}.
  - {1}, {2}, {3}, [4, 2m−3], {2m−2}, {2m−1}, {2m} partition {1..2m} (for m ≥ 4, 2m − 3 ≥ 5).
  - In each case, the listed constraints are a subset of {s_y = + : 2 ≤ y ≤ y\*} ∪ {s_{y\*+1} = −} ∪ {s_{y\*+2}
    = sub-case}. For interior cases y\*+2 ≤ 2m−1 is an inner point. The closed constraints (η ≥ 0 / η ≤ 0) hold
    because s_y = + ⇔ η_y ≥ 0.
  - Windows are 6 distinct inner points: interior windows y\*−2..y\*+3 ⊂ [2, 2m]; the left window omits 2m−1; the
    right window omits 3.
  - The interior case depends on the parity of y\* and on s_{y\*+2}. A translation by an even amount preserves
    ε_x = (−1)^{x+1}, hence the δ-sign constraints and the case.
- **Lemma 2.2.**
  - For fixed θ, ℓ, M₀, every coefficient of F is affine in κ. The slack polynomials do not depend on κ, so
    (1−t)·[identity at 0] + t·[identity at κ₁] is the identity at κ = tκ₁.
  - Each leaf of the JSON stores a single mixture used by both endpoint certificates, so θ is the same at both
    ends.
  - κ = 1/(2m−1) ∈ (0, 1/7] for m ≥ 4, and max(M₀, M₁) = 6 over all 14 mixtures, so λ ∈ Δ for every m ≥ 4.
    It is checked directly for every m tested below.
- **Vertex principle.**
  - All bounds are affine in (r_x, s_x) per point. UP and LP are bilinear only across distinct points x ≠ y
    (no bound with x = y occurs). Inner triangles and max-edge slacks contribute nothing nonlinear.
  - So P is multilinear in (σ_x, δ_x). This was asserted on every expanded P: no square and no σ_xδ_x term.
- **Lemma 3.2.**
  - The identity RHS − LHS = g + ½η_c(1−η_b) + ½(−η_e)(1+η_f) − ½η_aη_b is verified symbolically.
  - The monotonicity argument, and the corner values ½, 3/2, ½, 1, are correct.
  - The exact minimum of RHS − LHS over the 4096 case-box vertices is 0 (`av_lemma32_output.txt`).
- **§3.4.** Each step follows from the above.

### 2.2 Own exact verifier for m ≥ 4 (`av_poly.py`, `av_verify.py` → `av_verify_output.txt`)

For each case, m and window placement, the verifier:
1. recomputes the window and η-pattern from the case table (not from the JSON) and compares them with the JSON's
   pattern and box;
2. builds λ_i ∈ Δ_n as a full length-n vector for this m;
3. builds the **full** functional Σθ_i[Σ_{u<v} 4Lλ_uλ_v d_uv] − Σ_E d in the distance symbols (d₀₁ = 1);
4. interpolates the multipliers with t = 7/(2m−1);
5. writes each slack directly in distance symbols: Ptolemy in its 3 pairings, triangle via 0/1, inner triangles,
   max-edge on cycle edges (asserted), and 1 − s₂, 1 − r_{2m};
6. subtracts the far slacks Σ_far(1 − d_e);
7. requires the remainder to be P(r, s) + Σ slack_xy d_xy, with constant slack_xy ≥ 0 and no other variable;
8. rewrites P in (σ, δ), asserts multilinearity, and evaluates P at all 4096 vertices of the case box in integer
   arithmetic.

Results:
- **m = 4..41, 50, 63, 64, 101, 500, 1001.** Every admissible interior placement (every y\* of the right parity
  in [4, 2m−3], hence both windows touching 2 and windows touching 2m) for m ≤ 64. For m ≥ 101, the 4 extreme
  positions at each end plus ~12 spread positions.
- **4308 placements, 616 distinct polynomials P, all identities exact, all 4096-vertex minima ≥ 0. ALL CHECKS
  PASSED.**
- At m = 4 (t = 1) the minima equal the JSON's κ = 1/7 minima. The minimum over all placements is 0 in 13 cases;
  for R2b it is 9771252/35874265, at m = 4.
- `r39_certs_alt.json` (display certificates for A, A2) also passes (`av_verify_alt_output.txt`).

### 2.3 Every m ≥ 4 at once, with m symbolic (`av_symbolic.py` → `av_symbolic_output.txt`, `av_symbolic_alt_output.txt`)

- **Construction (sympy).** m is a symbol. L = (4m−1)²/(4(2m−1)) and λ = (ℓ_W, 2m−1−M₀, 2m−1−M₁)/(4m−1) are built
  from the definitions, not from (2.2)/(2.3). Far edges contribute −(2m − #local) after their slacks. The
  interpolated multipliers are subtracted, and m = (1+κ)/(2κ) is substituted.
- **Checks.**
  - Every coefficient of the residual is a polynomial of degree ≤ 1 in κ.
  - slack_xy ≥ 0 at κ = 0 and κ = 1/7. In fact all slack_xy are 0.
  - P(0) and P(1/7) are multilinear and ≥ 0 at all 4096 vertices.
  - **Their exact minima equal the JSON's stored minima for all 28 endpoint certificates** (0 except R2b:
    1/2 and 9771252/35874265).
- **Consequence.** For every m ≥ 4 and every vertex v, P_m(v) = (1−7κ)P(0)(v) + 7κ·P(1/7)(v) ≥ 0.

### 2.4 m = 2, 3 (`av_small.py` → `av_small_output.txt`)

- **Regions.** The regions are recomputed from the first-sign-change rule and agree with the JSON: 6 for m = 2,
  10 for m = 3.
- **Tiling.** For each region, the leaf boxes lie inside the region box and cover it; this is an exact
  grid-refinement test, where every cell of the common refinement is covered.
- **Certificates.** For each leaf: λ_i ∈ Δ, θ ∈ Δ; the full n×n functional with no far edges; the identity exact;
  P multilinear; P ≥ 0 at all vertices of the leaf box; the minimum equal to the JSON's.
- **Result.** C₅: 12 boxes, C₇: 11 boxes; positive margins 4/45 (two regions), 6/37, 8/75, 6/55, 6/35, as
  claimed. Every sign vector lies in exactly one region. **ALL CHECKS PASSED.**

### 2.5 Coverage (`av_coverage.py` → `av_coverage_output.txt`)

- **Exhaustive check (m = 4..12).** This complements the proof in §2.1 and is independent of the y\*
  bookkeeping. For every sign vector s ∈ {+,−}^{2m−1} (8.4 million at m = 12), I listed all placed cases (every
  case type, every admissible placement) whose pattern s satisfies.
  - Every vector is covered (multiplicity 1–6).
  - The first-change case is among those satisfied: all vectors for m ≤ 7, 20000 sampled for m ≥ 8.
- **Constraints are essential.** On the box without the η-sign constraints, the m = 4 polynomial P (the κ = 1/7
  endpoint) of every case has negative vertices, with minima between −1 and −2.07 (`av_mutation_output.txt`). So the coverage argument carries real weight, and it
  is correct.

### 2.6 Mutation tests (`av_mutation.py` → `av_mutation_output.txt`)

The verifier rejects every corrupted certificate tried:
- a multiplier changed by +1/1000;
- a multiplier scaled by 0.999;
- θ not normalized;
- M₀ shifted by 1;
- a δ-interval flipped in the JSON box;
- a window weight changed;
- a triangle lower bound L1− renamed L1+.

### 2.7 Adversarial search [num] (`av_chain.py`, `av_adversarial.py` → `av_adversarial_output.txt`; `av_hlp.py` → `av_hlp_output_{a,b,c,d}.txt`)

**(a) End-to-end chain on CAT(0) configurations.**
- **Setup.**
  - m = 2..12; 7 spaces × 11 values of m × 400 = **30 800 configurations**.
  - Spaces:
    - ℝ² and ℝ³: generic; uniform in the near-region ellipse; 3-cluster.
    - The hyperbolic plane H²: hyperboloid model, stable Poincaré distance formula.
    - Random metric trees.
    - ℝ × tree (ℓ² product).
    - Perturbed L-optimal tripods, realized in ℝ³, as tree tripods and in H². Perturbations 10⁻⁶–0.3; 30% with a
      neighbour of the singleton moved to the bisector ("dip").
    - Staircase configurations: points near 0, near 1 or on the bisector.
  - Each configuration is normalized by a rotation and scaling, then sent to the far lemma or to its case and
    placement. The interpolated certificate is evaluated on the **true** metric: Φ_θ(d), every multiplier term,
    every far term, and P both as the residual and directly from the exact polynomial.
- **Results.**
  - All 14 cases and all 12 small-m region names occur (per-m counts are in the (b) output). No configuration
    failed to find its box.
  - A first run of this script stopped on an H² configuration. The cause was my own hyperboloid distance formula:
    catastrophic cancellation for nearby points broke the triangle inequality by about 10⁻⁷. I replaced it with
    the stable Poincaré formula, checked it against mpmath to 2·10⁻¹⁶, and reran. This was not an R39 issue.
  - Over all near configurations, min Φ_θ/Σ_E d = −2.2·10⁻¹⁶. This is rounding at exact zeros: tree
    configurations realize the tight families exactly.
  - min P = −2·10⁻¹⁶; min hypothesis/far term = −3.3·10⁻¹⁶; max |P_residual − P_direct| = 1.3·10⁻¹⁴.
  - max Σ_E d / C(d) approaches L_m only at the perturbed tripods: L_m − max = 6·10⁻⁷ to 2·10⁻⁵ for m = 2..12.
    In every other space it is ≥ 2·10⁻³ below L_m. The closest are the staircase samples at m = 2, which are
    near-tripods by construction.

**(b) Semimetrics satisfying only (H): LP search.**
- **Setup.**
  - Fix (r_x, s_x) for all inner points. These come from Euclidean configurations, which are feasible by
    construction, or from synthetic staircase, dip and uniform samples.
  - The inner distances then range over the (H)-polytope:
    - bounds from the triangle inequality via 0/1 and from Ptolemy on {0,1,x,y} in all three pairings;
    - d_{x,x+1} ≤ 1;
    - all inner triangle inequalities.
  - Test 1 minimizes the applicable certificate Φ_θ over the polytope by LP. It must be ≥ P(σ, δ).
  - Test 2 maximizes Σ_E d − L·C(d) by cutting planes (max t s.t. t ≤ Σ_E d − 2Lλ_jᵀDλ_j over a growing λ-set).
    Each LP value is an upper bound at those (r, s). New λ's come from multistart SLSQP; candidate violations are
    re-checked with exact KKT support enumeration for n ≤ 13.
  - A short hill-climb runs around promising (r, s).
- **Results.**
  - Four batches, m = 2..12: 10 740 sampled (r, s), of which 6 337 gave nonempty (H)-polytopes. Hill-climb
    settings: threshold −10⁻³ (batches a, b) or −2·10⁻² with 25 steps (batches c, d); the hill-climb evaluations
    come on top of these counts.
  - **Test 1:** min of the certificate LP = +5.1·10⁻⁶ > 0, and min (LP value − P(σ, δ)) = −1.6·10⁻¹⁵ (rounding;
    the identity forces ≥ 0).
  - **Test 2:** the cutting-plane upper bound for max_d (Σ_E d − L·C(d)) is negative at every sampled (r, s),
    with largest value −8.4·10⁻⁶, near a perturbed tripod at m = 2. 0 candidate counterexamples.
  - All 14 cases and all 6 + 10 small-m regions occur.

### 2.8 L_m and the lower-bound grouping (`av_Lm.py` → `av_Lm_output.txt`)

L(G) = max over π: V → {1,2,3} of ω(cut weights), with ω(x,y,z) = (xy+yz+zx)²/(4xyz) when 1/x, 1/y, 1/z form a
triangle, else the largest flattening max(x+y, y+z, z+x).
- **Brute force over all 3ⁿ maps, n = 3..13.** L = (4m−1)²/(4(2m−1)) exactly. The optimal maps are exactly the n
  partitions "singleton c + two alternating classes".
- **Exact DP over the achievable cut-weight triples of C_n, m = 1..40.** Same value. The optimal triples are the
  permutations of (2m−1, 1, 1).
- **Corollary B's grouping.** {0,2,…,2m−2} | {1,3,…,2m−1} | {2m} has cut weights (2m−1, 1, 1) and
  ω = (4m−1)²/(4(2m−1)) = 2m + 1/(4(2m−1)) (checked m = 1..199).
- **Cross-check of ω.** The closed form agrees with the root definition of REPORT Cor. I.2 (Σ√(1 − c_k/ρ) = 1)
  to 10⁻⁴⁹ for all triples with entries ≤ 25.

### 2.9 Labels

- **[proved].** Correct for the normalization, the far lemma, Lemma 1.1, Lemma 2.1, the coverage, Lemma 2.2 and
  Lemma 3.2: each has a complete short proof, and I re-derived each.
- **Overstated.** The "dip families [proved]" remark (P2) is a sketch; it is not used in the proof.
- **[computer-assisted, rigorous].** Justified for Propositions 3.1 and 4.1: this audit is a third,
  independent exact implementation. R39 §8 item 2 ("checked by two implementations of my own; no third-party
  audit") can now be updated.
- **[num].** Correctly confined to §2.5 (4-point window failure), §6 and the equality-case remarks.
- **Corollary B: [proved — given R1 Thm 2, [E] Thm 4.3 + E-Cor 3.4 + completion; the lower bound uses (T)].**
  Honest.
  - The upper bound needs exactly: price metrics realized in CAT(0) ([E]); CAT(0) ⇒ Ptolemy (classical, FLS); hence
    (H) for every longest edge; Theorem A; and C(d) ≤ δ(V) (R1 Thm 2).
  - The lower bound needs (T), through GRAPH_TENSORS Thm G1, and the grouping above.
  - Theorem A itself is a statement about finite semimetrics and is independent of the preprints, as R39 says.
  - Only the m = 1 remark in §0 (P3) needs its source adjusted.

---

## 3. Files (all in the auditor's working folder)

| file | content |
|---|---|
| `av_poly.py` | exact polynomial toolkit (Fractions) |
| `av_verify.py` → `av_verify_output.txt`, `av_verify_alt_output.txt` | full-functional exact verifier, m ≥ 4, every placement (§2.2) |
| `av_symbolic.py` → `av_symbolic_output.txt`, `av_symbolic_alt_output.txt` | m symbolic: affinity in κ, endpoint polynomials, all 28 endpoint minima (§2.3) |
| `av_small.py` → `av_small_output.txt` | m = 2, 3: full window, tiling, coverage (§2.4) |
| `av_coverage.py` → `av_coverage_output.txt` | exhaustive coverage m = 4..12 (§2.5) |
| `av_mutation.py` → `av_mutation_output.txt` | mutation tests; the sign constraints are essential (§2.6) |
| `av_lemma32.py` → `av_lemma32_output.txt` | Lemma 3.2 identity and bound; display-λ anchor order (P1) |
| `av_chain.py`, `av_adversarial.py` → `av_adversarial_output.txt` | end-to-end chain on CAT(0) configurations (§2.7a) |
| `av_hlp.py` → `av_hlp_output_{a,b,c,d}.txt` | (H)-only LP / cutting-plane search (§2.7b) |
| `av_Lm.py` → `av_Lm_output.txt` | L(C_{2m+1}), the grouping, ω cross-check (§2.8) |

Run with `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I <script>`.
`av_verify.py` takes `[certs.json] [std | m1,m2,…]`. The pools use ≤ 6 workers (`av_hlp.py`: 3).
