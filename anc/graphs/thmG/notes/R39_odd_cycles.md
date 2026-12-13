# R39 — Odd cycles: τ(C_{2m+1}) = 2m + 1/(4(2m−1)) for every m ≥ 2

Date: 2026-11-29. Labels (as in R24/R37):
- [proved]: complete elementary proof, given here;
- [computer-assisted, rigorous]: a finite computation in **exact rational arithmetic**, checked by two independent
  implementations (the search-side exact check and an independent sympy/fractions verifier); no floating point
  enters any accepted check;
- [proved — given cited inputs]: rests on R1 Thm 2 and [E] Thm 4.3 + E-Cor 3.4 + completion (unrefereed preprints),
  and on (T) for lower bounds;
- [num]: floating-point evidence only;
- [open].

Scripts: `r39_*.py`, outputs `r39_*_output.txt`, certificates `r39_*certs*.json`. Run with
`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I <script>` (pools ≤ 12 workers). No
existing file was modified.

## 0. Summary

| statement | status |
|---|---|
| **Theorem A (all odd cycles).** For every m ≥ 2, every semimetric d on ℤ_{2m+1} that satisfies the triangle inequality and Ptolemy's inequality on the quadruples containing a longest cycle edge (hypothesis (H) of R37) satisfies Σ_E d ≤ L_m·C(d), L_m = 2m + 1/(4(2m−1)). In particular this holds for any 2m+1 points of a CAT(0) space | **[computer-assisted, rigorous], uniform in m.** The elementary reductions (§2) are [proved]. One *fixed* finite computation covers all m ≥ 4: 14 local certificates on 6-point windows, each on a single box, each given at the two endpoints κ = 0 and κ = 1/7 of the parameter κ = 1/(2m−1) (28 × 4096 exact vertex values). m = 2, 3: 23 full-window certificates (§4) |
| **Corollary B.** τ(C_{2m+1}) = L(C_{2m+1}) = 2m + 1/(4(2m−1)) for **every** m ≥ 2 (and m = 1, τ(K₃) = 9/4, by R7 Thm T / [N]; Theorem A is not used there) | [proved — given R1 Thm 2, [E] Thm 4.3 + E-Cor 3.4 + completion; the lower bound uses (T)] |
| This closes the interval [2m + 1/(4(2m−1)), 2m + 1/(2m+2)] of R7 §4 at its left end for all m (before: m ≤ 5, R37) | same |
| **Localization lemma** (§2.2): with 01 a longest edge, a certificate whose λ lives on {0,1} ∪ W only needs the window W; every other cycle edge is replaced by its bound 1 | [proved] |
| **κ-affinity** (§2.4): the localized functional is affine in κ = 1/(2m−1); certificates at κ = 0 and κ = 1/7 interpolate to all m ≥ 4 | [proved] |
| **Coverage** (§2.3): the near region is covered by 14 window cases, determined by the first sign change of η_x = (−1)^{x+1}(d_x0 − d_x1) | [proved] (also checked exhaustively on sign vectors, m ≤ 9) |
| The m → ∞ limit of the generic case is a 5-term inequality with a 3-line proof (§3.3) | [proved] |
| Counterexample? | **None.** The inequality is true for all m |
| End-to-end chain on CAT(0) configurations, m = 4, 5, 6, 8, 12 (ℝ², ℝ³, trees, ℝ × tree, perturbed optimal tripods) | [num]: all certificates ≥ 0 on true metrics; max Σ_E d / C(d) → L only at the optimal tripods |

**What made a uniform proof possible.** R37 needed 2^{2(2m−1)} vertices per box (2^{18} for C₁₁) and found no pattern in
its LP certificates. Three observations remove every dependence on m:
1. **Localization.** After the normalization "d₀₁ = 1 is a longest cycle edge", *every* cycle edge is ≤ 1. A certificate
   λ supported on {0, 1} ∪ W, for a short window W of consecutive inner points, never looks at the other points: their
   edges are bounded by 1, and that is exactly their value on the tight families. A 6-point window suffices (a
   4-point window does not [num], §2.5).
2. **The first sign change of η.** In the coordinates η_x = (−1)^{x+1}(d_x0 − d_x1) the tight family F_c is the
   staircase η = (+, …, +, ∗, −, …, −) with the step at c. The first index where η turns negative locates the step,
   and the window around it sees at most the two adjacent families F_{c−1}, F_c (or one "dip", §2.5). This gives
   14 window cases, independent of m.
3. **κ-affinity.** With window weights fixed and the two anchors 0, 1 carrying the rest of the class masses, all
   coefficients of the localized functional are affine in κ = 1/(2m−1). So two exact certificates (κ = 0 and
   κ = 1/7) prove the case for every m ≥ 4.

All 14 cases close on a **single box each**, so the whole proof for m ≥ 4 is 14 boxes (R37 needed 6–9 boxes for one
value of m).

## 1. Setting

Vertices ℤ_n, n = 2m + 1; edges E = {i, i+1}; for a semimetric d put C(d) := 2 max_{λ∈Δ} λᵀDλ (R1 Thm 2: C(d) ≤ δ(V)
at spectral points) and, for λ ∈ Δ,

  Φ_λ(d) := Σ_{u<v} 4L λ_uλ_v d_uv − Σ_E d,   L = L_m = (4m−1)²/(4(2m−1)) = 2m + 1/(4(2m−1))   (R7 Prop 4.1).

**Lemma 1.1 (R37) [proved].** If Σ_i θ_iΦ_{λ_i}(d) ≥ 0 for some θ ∈ Δ and λ_i ∈ Δ, then Σ_E d ≤ L·C(d).
(Some Φ_{λ_i}(d) ≥ 0, and Σ_{u<v} 4Lλ_uλ_v d_uv = 2L λᵀDλ ≤ L·C(d).)

**Hypothesis (H)** (R37 §1). d is a semimetric on ℤ_n (triangle inequality) and, for some longest cycle edge e,
Ptolemy's inequality holds on every quadruple containing e, in all three pairings. CAT(0) ⇒ Ptolemaic (R37 Lemma 1.2,
Foertsch–Lytchak–Schroeder).

**Normalization (R37 §2.1) [proved].** Rotate so that e = 01; if d₀₁ = 0 all cycle edges are 0 (01 is longest) and the claim is trivial; otherwise scale to d₀₁ = 1.
Then every cycle edge is ≤ 1 (**max-edge inequalities**). No reflection is used below.

**Far lemma (R37 Lemma 2.1) [proved, all m ≥ 2].** If σ_x := d_x0 + d_x1 ≥ 2 for some x, uniform weights on {0,1,x}
give C(d) ≥ 4/3, and Σ_E d ≤ n ≤ (4/3)L. So it remains to treat the **near region**: σ_x ∈ [1, 2] for all inner x.

**Coordinates.** For an inner point x ∈ I = {2, …, 2m}: r_x = d_x0, s_x = d_x1, σ_x = r_x + s_x ∈ [1, 2],
δ_x = r_x − s_x ∈ [−1, 1] (triangle inequalities of {0, 1, x}), and

  **η_x := ε_x δ_x,  ε_x := (−1)^{x+1}**   (ε = −1 on even x, +1 on odd x).

Put η₁ := +1 (point 1) and η_{2m+1} := −1 (point 0, read as position 2m+1). Positions 1, 2, …, 2m+1 run along the
path 1, 2, …, 2m, 0.

**Bounds** for inner x, y (d₀₁ = 1), as in R37 §2.4: U0 = r_x + r_y, U1 = s_x + s_y (triangle via 0, via 1),
UP = r_x s_y + s_x r_y (Ptolemy, diagonals {x,y},{0,1}); L0± = ±(r_x − r_y), L1± = ±(s_x − s_y),
LP± = ±(r_x s_y − s_x r_y) (Ptolemy, the other two pairings). For consecutive x, y = x+1:
UP = ½(σ_xσ_y + η_xη_y) (because δ_xδ_y = −η_xη_y).

**Tight families in η-coordinates [proved].** For c ∈ {2, …, 2m} the collapsed family F_c (R37 §7.1) is
{τ_x = 1 for x ≠ c; η_x = +1 for x < c; η_x = −1 for x > c}: a **staircase** with its step at c. (R37: for x < c,
δ_x = −1 iff x even, i.e. η_x = +1; for x > c, δ_x = −1 iff x odd, i.e. η_x = −1.) On F_c, Φ_λ ≡ 0 for every λ on
face(c) = {class masses (2m−1, 2m−1, 1)/(4m−1)}. Along the cycle (with η₁ = +1 for point 1 and η = −1 for point 0), a
cycle edge other than 01 has length 0 at the vertices of the box exactly when η changes sign across it, and length 1
otherwise; the edge 01 is the exception (η changes sign, length 1) — this is where the odd parity sits.

## 2. The reduction

### 2.1 Window certificates

Let W ⊂ I be a set of inner points (the *window*), u = 1/(4m−1), and λ = u·ℓ with

  ℓ_x ≥ 0 (x ∈ W) fixed rationals,  ℓ₀ = (2m−1) − M₀,  ℓ₁ = (2m−1) − M₁,  Σ_W ℓ = M₀ + M₁ + 1,   (2.1)

so that Σλ = 1 and λ is supported on S = {0, 1} ∪ W. (On a face, M₀, M₁ are the window masses of the two big classes
and the window carries one defect of mass 1; but (2.1) is only a parametrization.) λ ∈ Δ iff M₀, M₁ ≤ 2m − 1.

With κ := 1/(2m−1) one has 4Lu² = κ, hence

  K₀₁ = 1/κ − M₀ − M₁ + κM₀M₁,  K₀ₓ = (1 − κM₀)ℓ_x,  K₁ₓ = (1 − κM₁)ℓ_x,  K_xy = κℓ_xℓ_y  (x, y ∈ W).   (2.2)

### 2.2 Localization lemma [proved]

Fix a set 𝓛 of *local* cycle edges: 01, the edges with both ends in W (n_int of them) and some of the edges between
W and {0, 1} (n_coord of them, i.e. 12 if 2 ∈ W and 2m0 if 2m ∈ W, optionally). All other cycle edges are *far*;
there are n_out = 2m − n_int − n_coord of them.

**Lemma 2.1.** Under the normalization, Φ_λ(d) ≥ F(d) for

  F := c₀ + Σ_{x∈W} [(1 − κM₀)ℓ_x − e₀ₓ] r_x + [(1 − κM₁)ℓ_x − e₁ₓ] s_x + Σ_{x<y∈W} [κℓ_xℓ_y − e_xy] d_xy,
  c₀ := n_int + n_coord − 2 − M₀ − M₁ + κM₀M₁,   (2.3)

where e = 1 on local cycle edges and 0 otherwise.

*Proof.* Σ_{u<v} K_uv d_uv only involves pairs in S. Split Σ_E d into d₀₁ = 1, the local edges, and the far edges;
each far edge is ≤ 1 (max-edge), so Φ_λ(d) ≥ Σ_{u<v∈S} K_uv d_uv − 1 − Σ_{local ≠ 01} d_e − n_out. Insert (2.2) and
2m = 1/κ + 1: K₀₁ − 1 − n_out = c₀. ∎

So F depends on the window W, the weights (ℓ_W, M₀) and κ — **not on m otherwise, and not on any point outside W**.
On a tight family F_c with c ∈ W and both neighbours of c in W, every far edge has length exactly 1 (it joins the two
big classes), so Lemma 2.1 loses nothing there.

### 2.3 Coverage: the first sign change [proved]

For a configuration in the near region put s_y = + if η_y ≥ 0 and s_y = − otherwise (positions y = 1, …, 2m+1;
s₁ = +, s_{2m+1} = −), and let **y\* = min{y : s_{y+1} = −}** (first sign change). Then s_y = + for all y ≤ y\*,
s_{y\*+1} = −. With s_{y\*+2} the next sign (when it exists) this gives, for m ≥ 4, the following 14 cases (their certificates
are listed in Table 3.1):

| y\* | sub-case | case | window W | constraints (closed: η ≥ 0 for +, η ≤ 0 for −) |
|---|---|---|---|---|
| 4 ≤ y\* ≤ 2m−3, odd / even | s_{y\*+2} = − | A / A2 | y\*−2, …, y\*+3 | η ≥ 0 at y\*−2, y\*−1, y\*; η ≤ 0 at y\*+1, y\*+2 |
| 4 ≤ y\* ≤ 2m−3, odd / even | s_{y\*+2} = + | C / C2 | y\*−2, …, y\*+3 | η ≥ 0 at y\*−2, y\*−1, y\*, y\*+2; η ≤ 0 at y\*+1 |
| 1 | s₃ = − / + | L1a / L1b | 2, 3, 4, 5, 6, 2m | η₂ ≤ 0; η₃ ≤ 0 / ≥ 0 |
| 2 | s₄ = − / + | L2a / L2b | same | η₂ ≥ 0, η₃ ≤ 0; η₄ ≤ 0 / ≥ 0 |
| 3 | s₅ = − / + | L3a / L3b | same | η₂, η₃ ≥ 0, η₄ ≤ 0; η₅ ≤ 0 / ≥ 0 |
| 2m | — | R0 | 2, 2m−4, …, 2m | η ≥ 0 at all window points |
| 2m−1 | — | R1 | same | η ≥ 0 at 2, 2m−4, …, 2m−1; η_{2m} ≤ 0 |
| 2m−2 | s_{2m} = − / + | R2a / R2b | same | η ≥ 0 at 2, 2m−4, 2m−3, 2m−2; η_{2m−1} ≤ 0; η_{2m} ≤ 0 / ≥ 0 |

Every configuration satisfies the constraints of its case (s_y = + ⇒ η_y ≥ 0, s_y = − ⇒ η_y ≤ 0), and the cases
exhaust y\* ∈ {1, …, 2m}. For m ≥ 4 the windows are 6 distinct inner points, the left window {2, …, 6, 2m} does not
contain 2m − 1, and the right window does not contain 3. Interior windows are translates of the two canonical ones
(y\* = 25, 26 in the scripts) by an even amount, which preserves the parities and hence the case.

*Local edges.* Interior cases: the 5 window edges (n_coord = 0). If an interior window contains 2 or 2m, the edge 12
or 2m0 is declared far (bounded by 1; Lemma 2.1 allows this). End cases: the 4 window edges inside {2, …, 6} or
{2m−4, …, 2m}, plus the coordinate edges 12 and 2m0 (n_coord = 2).

### 2.4 κ-affinity and interpolation [proved]

By (2.3), for a fixed window, fixed weights and a fixed rational mixture θ, the functional F = F(κ) is affine in κ
(the 1/κ in K₀₁ cancels against n_out). A **certificate at κ** is a decomposition

  F(κ) = P + Σ_b μ_b·(slack of a valid inequality b) + Σ_{x<y∈W} slack_xy·d_xy,   μ_b ≥ 0, slack_xy ≥ 0,   (2.4)

with the valid inequalities of §1 for window pairs (U0, U1, UP, L0±, L1±, LP±), inner triangle inequalities among
window points, the max-edge inequalities 1 − d_e ≥ 0 for local edges, and 1 − s₂ ≥ 0, 1 − r_{2m} ≥ 0. P is a
polynomial in the window coordinates; it is **multilinear in (σ_x, δ_x)_{x∈W}** (no σ_xδ_x terms; R37 §2.5), so
P ≥ 0 on a box iff P ≥ 0 at its 2^{2|W|} vertices.

**Lemma 2.2.** If (2.4) holds at κ = 0 with multipliers (μ⁰, slack⁰, P⁰) and at κ = κ₁ with (μ¹, slack¹, P¹), and
P⁰, P¹ ≥ 0 on a box B, then for every κ ∈ [0, κ₁] the interpolated multipliers μ = (1−t)μ⁰ + tμ¹, t = κ/κ₁, give a
certificate at κ with P = (1−t)P⁰ + tP¹ ≥ 0 on B.

*Proof.* The slacks of the valid inequalities do not depend on κ, F(κ) = (1−t)F(0) + tF(κ₁), and (2.4) is linear in
(F, μ, slack, P). ∎

Mixtures must use the **same** θ at both endpoints (θ_iF_i(κ) is affine only for fixed θ); the search does exactly
this (§3.2). With κ₁ = 1/7 (m = 4), Lemma 2.2 covers every m ≥ 4, provided λ ∈ Δ, i.e. M₀, M₁ ≤ 7 for every λ in
the mixture (checked).

### 2.5 Why 6-point windows, and the "dip" families [proved / num]

- **A 4-point window fails** [num, `r39_explore_output.txt` (1)]. For the window {j−2, …, j+1} (λ on face(j−1) ∩
  face(j), supported on {0, 1, j−2, j−1, j, j+1}) consider configuration **A**: j−2, j−1 at their vertices, j and
  j+1 at the midpoint of 01, with d_{j,j+1} = ½ (allowed by Ptolemy on {0,1,j,j+1}: UP = ½). If ℓ_{j+1} > 0 the
  pointwise LP is negative at A (−0.011 for ℓ_{j+1} = ½); if ℓ_{j+1} = 0 it is 0 at A but negative as soon as j+1
  moves out (σ_{j+1} = 17/16: −0.031). Reason: when j sits on the bisector, UP_{j,j+1} = ½σ_jσ_{j+1} does not see
  η_{j+1}; the slack of A sits in the next edge (j+1, j+2) (≤ ½ + r_{j+2} instead of 1), which a 4-point window
  bounds by 1. One more point on each side fixes this.
- **Fake (dip) families** [proved]. The window cannot see parity: its far edges are all allowed to be 1. Hence a
  configuration that is locally a staircase with an extra sign flip next to the step — the *dip*
  (η = +, +, ∗, +, + around the defect d; both neighbours of d sit at the same vertex p) — is **locally tight**: with
  d on the bisector, d(d, p) = d(d, 1−p), so the localized edge sum 2m − 1 + 2d(d, p) equals the F_c value
  2m − 1 + d(d, p) + d(d, 1−p), while the 3-cluster geometry (hence max 2λᵀDλ over λ on {0,1} ∪ W) is that of F_c.
  At the optimal shape this gives F ≤ 0 for **every** window λ, with equality only for λ on the "dip face".
  Globally the parity forces another defect elsewhere, but a local certificate must still be exact on the dip.
  This is why the cases C, C2, L1b, L2b, L3b use λ on the "dip face" (class masses read off from the dip
  configuration). The only case without any locally tight family is R2b (the coordinate edge 2m0 has length 0 at its
  vertices); it has a positive margin.
- **The local tight families of each case** (defect, signs) are enumerated automatically (`r39_cases.py`,
  `families`): a defect d ∈ W, signs ±1 at the other window points consistent with the case, and no local edge of
  length 0 away from d. Candidate λ's: weights ℓ ∈ {0, 1, 2} on the non-defect window points, ℓ_d = 1, M₀ from the
  cluster of anchor 0.

## 3. Theorem A for m ≥ 4

### 3.1 Statement of the finite computation

**Proposition 3.1 [computer-assisted, rigorous].** For each of the 14 cases of §2.3 there is one rational mixture
θ of window λ's of the form (2.1) with M₀, M₁ ≤ 7, and exact certificates (2.4) at κ = 0 and at κ = 1/7 on the whole
case box (σ_x ∈ [1, 2], δ_x ∈ [−1, 1] with the δ-signs equivalent to the η-constraints), with P ≥ 0 at all 4096
vertices. Data: `r39_certs.json`; search log `r39_cases_output.txt`; independent verification
`r39_verify_output.txt`.

| case | window | η-constraints | #λ | #multipliers κ=0 / 1/7 | min vertex value κ=0 / 1/7 |
|---|---|---|---|---|---|
| A | y\*−2 … y\*+3 (y\* odd) | +,+,+ at y\*−2..y\*; −,− at y\*+1, y\*+2 | 5 | 15 / 17 | 0 / 0 |
| A2 | same, y\* even | same | 6 | 21 / 21 | 0 / 0 |
| C | y\*−2 … y\*+3 (y\* odd) | +,+,+; − at y\*+1; + at y\*+2 | 7 | 20 / 26 | 0 / 0 |
| C2 | same, y\* even | same | 5 | 19 / 22 | 0 / 0 |
| L1a | 2..6, 2m | 2:− 3:− | 5 | 21 / 25 | 0 / 0 |
| L1b | 2..6, 2m | 2:− 3:+ | 5 | 18 / 24 | 0 / 0 |
| L2a | 2..6, 2m | 2:+ 3:− 4:− | 5 | 13 / 19 | 0 / 0 |
| L2b | 2..6, 2m | 2:+ 3:− 4:+ | 7 | 16 / 18 | 0 / 0 |
| L3a | 2..6, 2m | 2:+ 3:+ 4:− 5:− | 5 | 13 / 19 | 0 / 0 |
| L3b | 2..6, 2m | 2:+ 3:+ 4:− 5:+ | 6 | 22 / 24 | 0 / 0 |
| R0 | 2, 2m−4..2m | all + | 4 | 17 / 24 | 0 / 0 |
| R1 | 2, 2m−4..2m | +,…,+, 2m:− | 4 | 16 / 22 | 0 / 0 |
| R2a | 2, 2m−4..2m | +,…,+, 2m−1:−, 2m:− | 4 | 12 / 19 | 0 / 0 |
| R2b | 2, 2m−4..2m | +,…,+, 2m−1:−, 2m:+ | 7 | 17 / 23 | 1/2 / 9771252/35874265 |

The mixtures (window weights in window order, θ, M₀) are listed in `r39_tables_output.txt`. Zero minima occur exactly
in the cases with a locally tight family; R2b has a positive margin.

### 3.2 How the certificates were found

`r39_cases.py`: for each case, the candidate λ's of §2.5 (243–513 per case); one LP over both endpoints with
**shared θ** (variables: θ, two copies of all multipliers, and t; constraints P^{(κ)}(v) ≥ t·(1 + Σσ)(v) at all
vertices and slacks ≥ 0, for κ ∈ {0, 1/7}); t\* ≥ 0 in every case at the root box, so no box was ever split. Then θ
is rationalized (`limit_denominator(60)` or `(600)`, then renormalized to sum 1), and for each endpoint the multipliers are made exact by
solving the active equality system (zero vertices, zero slacks, Σθ = 1) in rational arithmetic with the free
variables fixed at their rounded values (`r39_engine.py`, `exact_from`). Acceptance = exact slacks ≥ 0 and exact
P ≥ 0 at all 4096 vertices. Total run time ≈ 1 min (`r39_cases_output.txt`; the run is deterministic: a rerun
reproduced the content of `r39_certs.json` identically).

### 3.3 The generic case explicitly, and its m → ∞ limit by hand

Case A has a **single-λ** certificate, used for display (`r39_presentation_output.txt`; the certificate file
`r39_certs_alt.json` = `r39_certs.json` with A, A2 replaced passes the same verifier, `r39_verify_alt_output.txt`):

  window a, b, c, d, e, f = y\*−2, …, y\*+3,  ℓ = (1, 2, 1, 1, 2, 1),  anchors ℓ₀ = 2m−5, ℓ₁ = 2m−4 for y\* odd
  (M₀ = 4: the class of 0 contains b, e) and ℓ₀ = 2m−4, ℓ₁ = 2m−5 for y\* even [order corrected after audit],

i.e. λ = (1, 2, 1, 1, 2, 1; 2m−4, 2m−5)/(4m−1), on face(y\*) ∩ face(y\*+1) — the two families F_{y\*}, F_{y\*+1}
that meet case A. Multipliers (y\* odd; bounds as in §1, "T xy z" is d_xy ≤ d_xz + d_zy):

| κ | multipliers |
|---|---|
| 0 | UP(ab) 1, UP(bc) 1, U1(cd) 1, U0(de) 1, UP(ef) 1 |
| 1/7 | UP(ab) 9/14, UP(bc) 3/7, U1(cd) 4/7, UP(de) 3/7, UP(ef) 9/14; L0+(ae) 3/14, LP−(bf) 3/14; T ab f 1/14, T bc e 2/7, T cd a 1/7, T cd f 1/7, T de b 2/7, T ef a 1/14 |

For y\* even the verified display certificate in `r39_certs_alt.json` has the same shape (κ = 0: UP(ab), U1(bc),
U0(cd), UP(de), UP(ef)). The κ = 0 certificate is short enough to check by hand:

**Lemma 3.2 (limit of case A) [proved].** At κ = 0, (2.3) reads F = Σ_x ℓ_xσ_x − 4 − (ab + bc + cd + de + ef)
(ab := d_ab etc.). On the case box (η_a, η_b, η_c ≥ 0 ≥ η_d, η_e; σ ∈ [1, 2]; y\* odd),

  UP(ab) + UP(bc) + U1(cd) + U0(de) + UP(ef) ≤ σ_a + 2σ_b + σ_c + σ_d + 2σ_e + σ_f − 4,

hence F ≥ 0.

*Proof.* With UP = ½(σσ' + ηη') for consecutive points, U1(cd) = s_c + s_d = ½(σ_c − η_c + σ_d + η_d) and
U0(de) = r_d + r_e = ½(σ_d − η_d + σ_e + η_e) (c, e odd; d even), the difference RHS − LHS equals (identity checked
symbolically)

  g(σ) + ½η_c(1 − η_b) + ½(−η_e)(1 + η_f) − ½η_aη_b,
  g = σ_a(1 − σ_b/2) + 2σ_b − ½σ_bσ_c + ½σ_c + (3/2)σ_e + σ_f(1 − σ_e/2) − 4.

The two middle terms are ≥ 0 (η_c ≥ 0, η_e ≤ 0, |η| ≤ 1) and −½η_aη_b ≥ −½. g is multilinear and nondecreasing in
σ_a, σ_e, σ_f (coefficients 1 − σ_b/2 ≥ 0, 3/2 − σ_f/2 ≥ 0, 1 − σ_e/2 ≥ 0), so its minimum is at σ_a = σ_e = σ_f = 1,
where g = (3/2)σ_b − ½σ_bσ_c + ½σ_c − 1 ≥ ½ (values ½, 3/2, ½, 1 at the four corners). Hence RHS − LHS ≥ ½ − ½ = 0. ∎

(σ_d and the position of c cancel completely. Equality holds on F_{y\*} and F_{y\*+1}, e.g. η_a = η_b = η_c = 1,
η_d = η_e = η_f = −1, all σ = 1 except σ_c or σ_d.) For κ > 0 the K_xy-terms and the reduced anchor weights enter,
and the κ = 1/7 certificate needs triangle and Ptolemy lower bounds; we have no hand proof of the other 27 endpoint
certificates.

### 3.4 Proof of Theorem A for m ≥ 4

1. Normalize (01 a longest edge, d₀₁ = 1).
2. If some σ_x ≥ 2: far lemma.
3. Otherwise compute y\* and the case (§2.3), and place the case window (interior windows: translate the canonical one
   by an even amount).
4. Put κ = 1/(2m−1) ∈ (0, 1/7]. By Proposition 3.1 and Lemma 2.2 the interpolated certificate gives P ≥ 0 on the case
   box, which contains the window coordinates of the configuration; all multiplier terms in (2.4) are ≥ 0 by (H), the
   triangle inequality and the max-edge inequalities; so F ≥ 0.
5. Lemma 2.1: Σ_i θ_iΦ_{λ_i}(d) ≥ F ≥ 0 with λ_i ∈ Δ (M₀, M₁ ≤ 7 ≤ 2m − 1). Lemma 1.1 gives Σ_E d ≤ L_m·C(d). ∎

## 4. m = 2 and m = 3 (C₅, C₇)

For m ≤ 3 the 6-point windows do not fit, so the whole inner set is the window (no far edges; κ fixed). The same
first-sign-change split gives the regions "y\* = k, sub-case s_{k+2}" (6 regions for m = 2, 10 for m = 3), and the
same search with face λ's of the real families meeting each region (weights in ½ℤ; `r39_small.py`) certifies:

**Proposition 4.1 [computer-assisted, rigorous].** C₅: 6 regions, 12 boxes; C₇: 10 regions, 11 boxes; all exact
(`r39_small_m{2,3}_certs.json`, logs `r39_small_m{2,3}_output.txt`, verifier PART 4). Regions without a tight family
have positive margins (4/45, 6/37, 8/75, 6/55, 6/35).

This is a second proof of τ(C₇) = 121/20 (after R37) and a third of τ(C₅) = 49/12 (after R8/R9 and R37); it needs no
reflection normalization.

**Theorem A** for all m ≥ 2 follows from §3.4 and Proposition 4.1.

## 5. Verification

**Search side** (`r39_engine.py`): exact slacks and exact vertex values (Python `Fraction`) for every accepted
certificate.

**Independent verifier** (`r39_verify.py`, sympy + fractions, no code shared with the search) → `r39_verify_output.txt`
(and `r39_verify_alt_output.txt` for the display certificates): **ALL CHECKS PASSED**.
- PART 1 (uniform in m). For each of the 14 cases: θ ∈ Δ; window weights ≥ 0; M₀, M₁ ≤ 7; the localized functional
  is rebuilt from the cycle structure with κ a symbol and anchors 1/κ − M, and checked to be a polynomial of degree ≤ 1
  in κ; at κ = 0 and κ = 1/7 the identity (2.4) is checked with the stored multipliers, written directly in the
  distance symbols (Ptolemy in its three pairings, triangle via 0 / via 1, inner triangles, max-edge), slacks are
  constants ≥ 0, P contains no inner distance and is multilinear, and P ≥ 0 at all 4096 vertices; the leaf boxes tile
  the case boxes, which are recomputed from the η-patterns.
- PART 2 (end to end, explicit m = 4, 5, 6, 7, 11, 24). The case windows are placed in C_{2m+1} (interior windows at
  both extreme admissible positions, so windows touching 2 or 2m are included); the **full n×n functional**
  Σ_i θ_iΦ_{λ_i} is built with λ_i ∈ Δ (checked), the far edges get their own symbols, and
  Φ = P_m + Σ (interpolated multipliers × slacks) + Σ_far (1 − d_e) + Σ slack_xy d_xy is checked exactly, with
  P_m ≥ 0 at all vertices. (This part caught one subtlety during development: when an interior window touches 2 or
  2m, the edges 12 / 2m0 must be treated as far edges; see §2.3.)
- PART 3 (coverage). For m = 4, …, 9 every sign vector in {+, −}^{2m−1} falls into the case of its first change and
  satisfies that case's (translated) pattern.
- PART 4 (m = 2, 3). Full-window certificates against the full n×n functional, all vertex values, tiling, coverage.

What is assumed: correctness of sympy, Python `fractions`/integers; the elementary lemmas of §2 (short hand proofs,
not machine-checked; Lemma 2.1 and the κ-affinity are re-checked by PART 1/2, the coverage by PART 3).

## 6. Numerical checks [num] (sanity only)

- **End-to-end chain** (`r39_endtoend.py` → `r39_endtoend_output.txt`): m = 4, 5, 6, 8, 12; 300 configurations per
  space (ℝ², ℝ³, random metric trees, ℝ × tree, and perturbed L-optimal tripods with perturbation 10⁻⁶–0.3, some with
  a point moved to the bisector). Normalize, apply the far lemma or the case certificate (interpolated at
  κ = 1/(2m−1)) to the **true** metric. Results: min Φ/Σ_E d > 0 in every space (≥ 7.5·10⁻⁷ at the tripods, ≥ 0.14
  elsewhere); all hypothesis and far-edge terms ≥ −2·10⁻¹⁶; max Σ_E d / C(d) = 8.0357025 (L₄ = 8.0357143),
  10.0277582 (L₅ = 10.0277778), …, 24.0107851 (L₁₂ = 24.0108696), always at perturbed tripods; all 14 cases occur.
- **Exploration** (`r39_explore.py` → `r39_explore_output.txt`): (1) the 4-point window failure at configuration A;
  (2) the single λ (1,2,1,1,2,1) closes case A in one box for m = 4, …, 100 (float LP, t\* = 0); (3) for case C a
  single λ (1,2,1,[1],2,1) works for κ ≤ 1/9 but not at κ = 1/7 (t\* = −0.003), which is why mixtures are used.
- Earlier attempts recorded for completeness: the universal face vector λ\* alone fails (R37 §7.2); single λ's on
  4-point windows fail (above); the improved far lemma (σ_x ≥ 9n/(4L) − 1, → 5/4) is not needed — every case closes
  on σ ∈ [1, 2].

## 7. Consequences

**Corollary B [proved — given R1 Thm 2, [E] Thm 4.3 + E-Cor 3.4 + completion; the lower bound uses (T)].**
τ(C_{2m+1}) = L(C_{2m+1}) = 2m + 1/(4(2m−1)) for every m ≥ 2 (m = 1: the triangle, τ(K₃) = 9/4).
- *Upper bound.* At every spectral point the price metric on the 2m+1 sites is realized in a CAT(0) space, hence is
  Ptolemaic (R37 Lemma 1.2); Theorem A and R1 Thm 2 give Σ_E d ≤ L·C(d) ≤ L·δ(V).
- *Lower bound.* GRAPH_TENSORS Thm G1 with the grouping {0, 2, …, 2m−2} | {1, 3, …, 2m−1} | {2m} (R7 Prop 4.1).

So the classical hard family is settled: the interval [2m + 1/(4(2m−1)), 2m + 1/(2m+2)] of R7 §4 collapses to its
left end for all m, and R37's Conjecture P_cyc is a theorem. The odd-cycle case of R7's Conjecture K / R8's
Conjecture P holds.

**Remarks.**
1. *Only one quadruple family is used*: Ptolemy on {0, 1, x, y} for window points x, y, with 01 a longest edge;
   triangle inequalities among {0, 1} ∪ W; nothing about points outside the window.
2. *The obstruction is local.* For m ≥ 4 the inequality reduces to 14 configurations of 8 points (0, 1 and a 6-point
   window), independent of m. This "localization by the max-edge normalization" should apply to other sparse graph
   families whose tight configurations are 3-cluster tripods (e.g. odd cycles with pendant paths); not attempted.
3. R38 (the complement C̄_{2m+1}) is a different problem and is not affected.

## 8. What is not verified / open

1. **Preprint dependence** (Corollary B only): R1 Thm 2 (audited in `audit_n/`), [E] Thm 4.3 + E-Cor 3.4 +
   completion (spectral price metrics are CAT(0)), (T) for the lower bound. Theorem A is a statement about finite
   semimetrics and is independent of the preprints.
2. **Computer-assisted steps.** Propositions 3.1 and 4.1 are finite exact computations (28 endpoint certificates ×
   4096 vertices, plus 23 boxes for m = 2, 3), checked by two implementations of my own. No third-party audit (as in
   `audit_r24/`) and no Lean formalization yet; the certificates are natural `norm_num`/`decide` targets (degree ≤ 2
   multilinear polynomials in 12 variables at dyadic points).
3. **A fully human-readable proof** is open: only the κ = 0 endpoint of the generic case (Lemma 3.2) is proved by hand.
   A hand proof would need the remaining 27 endpoint certificates (or a smarter decomposition) — e.g. for the κ = 1/7
   endpoint of case A, 13 multipliers.
4. **Hypothesis minimality.** As in R37, Ptolemy is used only on quadruples containing the longest edge; whether the
   pair (0,1) suffices without the longest-edge normalization (R36's numerical observation) is not addressed.
5. **Equality cases** are not characterized (numerically: only the collapsed tripods of shape d_AB : d_Ac : d_Bc =
   (4m−3) : (2m−1) : (2m−1)).

## 9. Files

| file | content |
|---|---|
| `r39_engine.py` | window certificate LP: localized functional (2.3) as a function of κ, bounds, multilinear polynomials, LP, exact extraction by an exact active-set solve, exact vertex check |
| `r39_cases.py` → `r39_certs.json`, `r39_cases_output.txt` | the 14 cases for m ≥ 4: locally tight families, candidate λ's, joint LP over κ ∈ {0, 1/7} with shared θ, exact certificates |
| `r39_presentation.py` → `r39_presentation_output.txt`, `r39_certs_alt.json` | sparse single-λ certificates for cases A, A2 (display, §3.3) |
| `r39_small.py` → `r39_small_m2_certs.json`, `r39_small_m3_certs.json`, `r39_small_m{2,3}_output.txt` | m = 2, 3 with the full window (§4) |
| `r39_verify.py` → `r39_verify_output.txt`, `r39_verify_alt_output.txt` | **independent exact verifier**, PARTS 1–4 (§5) |
| `r39_tables.py` → `r39_tables_output.txt` | tables of cases, mixtures, margins |
| `r39_endtoend.py` → `r39_endtoend_output.txt` | end-to-end chain on CAT(0) configurations [num] |
| `r39_explore.py` → `r39_explore_output.txt` | exploration: 4-point window failure, single-λ behaviour [num] |


## Audit note (2026-11-29, `audit/AUDIT_R39.md`)

Independent adversarial audit: **NO ERROR FOUND** — no error or gap in Theorem A or in Corollary B's dependence
statement.
- All elementary steps re-derived by hand (normalization, far lemma, (2.2), c₀ and Lemma 2.1 including windows
  touching 2 or 2m and the end windows, the coverage argument for every m ≥ 4, Lemma 2.2, the vertex principle,
  Lemma 3.2).
- Own exact verifier written from scratch (reads only the JSON): the FULL n×n functional for m = 4..41, 50, 63, 64,
  101, 500, 1001, every admissible window placement for m ≤ 64 (4308 placements, 616 distinct polynomials P), all
  identities exact, all 4096-vertex minima ≥ 0; all 28 endpoint minima match Table 3.1.
- A symbolic-in-m check (sympy, m a symbol, m = (1+κ)/(2κ)) for all m ≥ 4 at once; m = 2, 3 re-verified.
- Adversarial CAT(0) and (H)-only searches found no violation.
- Presentation fixes (applied above where marked): P1 the anchor order of the display certificate in §3.3 (was
  swapped for y\* odd; the JSON data were correct); P2 the "dip families" paragraph of §2.5 is an explanation, not a
  [proved] step (not used in the proof); P3 m = 1 is not covered by Theorem A; P4 `r39_verify.py` has a vacuous
  `assert … or True` on the stored minima (the minima are nevertheless correct, recomputed by the audit); P5 nits:
  P is itself multilinear in (σ, δ) (not via R37 §2.5's Ψ); the far edges use the max-edge bound, which involves
  points outside the window; "14 configurations of 8 points" means 14 cases (boxes) on 8 points.
