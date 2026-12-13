**VERDICT: NO ERROR FOUND** — no error or gap in Theorem G, Theorem U, the elementary lemmas, the coverage argument
or the κ-ranges, and the dependence statements of Corollaries U and G are honest. There are presentation issues
(P1–P6 below). P1 and P2 are real overstatements in the **title** and the **summary table**: as written they say
τ(G) = L_N for *every* unicyclic graph, which is false (τ(net) = 5 < 81/16 = L_6). The body (Corollary U) has the
correct hypothesis.

# AUDIT_R43 — adversarial audit of `R43_unicyclic.md` (Theorem G: Σ_E d ≤ L_N·C(d) for every non-bipartite G under (H_G))

Date: 2026-11-29. Auditor: independent agent. All scripts and outputs are in the auditor's working folder. The
audit scripts read only the certificate JSON files and the write-ups. No `r43_*`/`r39_*` code was imported or copied.
I read `r43_verify.py` and its output only after my own verifier was finished, to compare (§3.4). No existing file was
modified.

**Versions.** R43 changed while the audit was running.
- At the start: md5 `c4aa21da325b66d08b1857c1171480bf` (13:21:56, 31 263 bytes); snapshot `R43_snapshot_c4aa21da.md`.
- Revision at 13:48:24: md5 `c7f0a8c154a107d15185fc614fcd42ed` (37 758 bytes); snapshot `R43_snapshot_c7f0a8c1.md`.
  It adds the "Tight families" paragraph (§1), refines Case IIi (only A/A2 are needed), adds Lemmas 3.5 and 3.6
  (hand proofs), fills §7 (which had read `RESULTS_PLACEHOLDER`, with an empty `r43_endtoend_output.txt`), and
  rewrites Remarks 2–3.
- **This report audits the 13:48 revision.** Every new statement in it was re-checked (§2.7, §2.8). The certificate
  JSON files did not change during the audit (all mtimes ≤ 13:17). Final re-check of the md5: see §8.

---

## 1. Issues found

| # | severity | location | issue | suggested fix |
|---|---|---|---|---|
| P1 | presentation (overstated title) | title line: "Conjecture U holds: τ(G) = \|E\| − 1 + 1/(4(\|E\|−2)) for unicyclic graphs" | The equality is false without a hypothesis. (a) Even-cycle unicyclic graphs are bipartite, with τ = N. (b) Odd-cycle unicyclic graphs with no degree-2 vertex on the cycle also fail. For the net (triangle + 3 pendants, N = 6), τ(net) = 5 (R30, audited) and L(net) = 5, but L_6 = 81/16. For the sun on C₅ (N = 10), L = 9 < 289/32 (`av43_lower_output.txt`). Theorem U (the upper bound) and Corollary U (with the degree-2 hypothesis) are correct as stated in the body. | "…for unicyclic graphs whose odd cycle has a vertex of degree 2 (Conjecture U), and an upper bound for every non-bipartite graph". |
| P2 | presentation (overstated summary row) | §0 table, "Goal 2: pendant paths, several pendant trees, all unicyclic graphs on ≤ 8 or 9 vertices — all special cases of Corollary U (no size limit)" | Not all unicyclic graphs on ≤ 8–9 vertices are special cases of Corollary U. The net (6 vertices), C₅ with pendants at all five cycle vertices (10 vertices) and every even-cycle unicyclic graph are exceptions. For the odd-cycle ones without a degree-2 cycle vertex, Theorem U gives only the upper bound L_N, which is not sharp (net: 81/16 vs 5). | "…all unicyclic graphs whose odd cycle has a degree-2 vertex (no size limit); for the others Theorem U is an upper bound only". |
| P3 | presentation (resolved during the audit) | §7 and `r43_endtoend_output.txt` in the 13:21 version | The [num] row of §0 ("27 graphs … every certificate ≥ 0 …") rested on §7, which read `RESULTS_PLACEHOLDER`, and on an empty output file. The 13:48 revision fills §7. `r43_endtoend_output.txt` (17 kB) and `r43_endtoend_general_output.txt` now exist and end with `PROBLEMS: 0`. | None needed now. This audit's own numerical chain (§5) independently gives the same picture. |
| P4 | presentation (label scope) | §1 "Tight families [proved]" (13:48) | The core claims are correct, and I re-derived them (§2.8): cut weights (N−2,1,1) force a degree-2 vertex c with G − c bipartite; C_{2m+1}+pendant has exactly the 2m families F_c; the contact masses and the optimal collapsed shape (2N−5):(N−2):(N−2) are right; the pendant edge is longest on every F_c. Like R39's "dip" paragraph, it motivates the case split and is not used in the proof. | Optional: say "explanation (not used in the proof)". |
| P5 | presentation (nits) | §3 first paragraph; §3.4; Prop 3.2 | (a) "Exactly one of the following holds for e*" is qualified "for unicyclic G". For general G there is a fourth position, e* a chord of C. §5 removes it by the choice of C (correct, §2.3), so a forward pointer to §5 would help. (b) Prop 3.2 says M₀, M₁ ≤ 8; the actual maximum is 6 (true, just loose). (c) The C₃ Case I "certificates" are κ-independent identities (Lemma 3.6), so "[0, 1/2]" in the §3.4 table understates them: they hold for every N ≥ 3. | Optional rewording. |
| P6 | side note (outside R43) | `GRAPH_TENSORS.md` l. 523: "theta graphs with a degree-2 vertex on an odd ear" | This propagates R43's results with a wrong criterion. A non-bipartite θ(a,b,c) has exactly one ear whose parity differs from the other two. The condition "G − c bipartite" holds iff c lies on **that** ear, which may be even: θ(2,3,3), θ(3,3,4), θ(4,3,5) all have L = L_N with c on the even ear, and c on an odd ear leaves an odd cycle. R43's 13:48 Remark 2 already states the general criterion correctly. | "theta graphs whose ear of the odd-one-out parity has length ≥ 2". |

None of P1–P6 affects Theorem G, Theorem U, Propositions 3.2/3.4, the small-cycle certificates, Lemmas 2.1, 2.2,
3.1, 3.3, 3.5, 3.6, the coverage, or Corollaries U and G as stated in the body.

---

## 2. Hand checks of the elementary steps (all correct)

### 2.1 Normalization and far lemma (general G, N ≥ 3)
- If d(e*) = 0, every edge has length 0 (e* is longest), and the claim is trivial. Otherwise scale d(e*) = 1. Both
  sides are 1-homogeneous, and (H_G) is scale-invariant. Every edge of G is then ≤ 1: these are the max-edge
  inequalities. They are used for the far edges and for the ME and coordinate slacks. This is the only role of
  "e* is a longest edge of G", and it is what makes chords, trees and other components harmless.
- Far lemma: uniform λ on {A₀, A₁, x} gives 2λᵀDλ = (4/9)(1 + σ_x) ≥ 4/3 when σ_x ≥ 2. Also Σ_E d ≤ N, and exactly
  (4/3)L_N − N = (N−3)²/(3(N−2)) ≥ 0 for all N ≥ 3 (`av43_lemmas_output.txt`). Here x may be any vertex outside e*,
  even an isolated one. In the near region every window point has σ ∈ [1, 2] and |δ| ≤ 1, so the boxes contain the
  configuration.

### 2.2 Lemma 2.1 for an arbitrary graph
- λ = ℓ/(2N−3) with anchor weights N − 2 − M: Σλ = 1, and λ ∈ Δ(V) iff M₀, M₁ ≤ N − 2.
- 4L_N/(2N−3)² = 1/(N−2) = κ, so K_{A₀A₁} = 1/κ − M₀ − M₁ + κM₀M₁ (checked symbolically).
- Σ_E d = 1 + Σ_local + Σ_far, with #far = N − 1 − n_int − n_coord. Then K_{A₀A₁} − 1 − #far = c₀, and
  Φ_λ = F + Σ_far(1 − d_e) is an exact identity.
- The identity needs only two things: every declared local edge is an edge of G, distinct from e*; and the support of
  λ is {A₀, A₁} ∪ W with W ∩ e* = ∅.
- Everything else is far, and each far edge is ≤ 1:
  - chords of C, including chords between window points or from window points to the anchors;
  - tree edges, including those at window vertices;
  - edges of other components and of other cycles.
- A far chord between two window points keeps the coefficient κℓ_xℓ_y of d_xy, exactly as a non-local pair in (2.3).
  The end-to-end checks of §4.2 confirm all of this on graphs with chords, extra cycles and extra components.

### 2.3 The case split and the choice of C in Theorem G — every configuration is covered
(H_G) fixes one longest edge e*. The proof must use that e*, and it does: Case I uses an odd cycle through e*; in
Cases IIa/IIi the frame is e* itself. So several longest edges cause no trouble.
- **e* on an odd cycle** → Case I with C an odd cycle through e*. In fact *any* odd cycle through e* works:
  - N ≥ n always, and N = n iff E(G) = E(C), i.e. G = C_n plus isolated vertices. That case is R39 (n ≥ 5) or K₃
    (Lemma 3.6 / R7).
  - Otherwise N ≥ n + 1, so κ ≤ 1/(n−1).
  - Chords of C are far edges. They can occur in Case I when the odd cycle cut off by the chord avoids e*, e.g.
    C₇ + chord (3,5) with e* = 01.
- **e* on no odd cycle** → e* is neither an edge nor a chord of any odd cycle C. A chord splits C into two cycles
  through the chord; their lengths add up to n + 2, so one of them is odd.
  - So e* meets C in at most one vertex.
  - If e* = {a, v} with a ∈ C, then v has no other neighbour on C. A neighbour w ∈ C ∖ {a} would close two cycles
    a–v–w–(arc of C)–a of different parities through e*. The case logic does not need this fact, but it shows that
    IIa never has edges from window to A₀.
- **e* an edge of an even cycle only, a bridge, or in another component.** These are exactly Cases IIa/IIi. They are
  tested in §4.2: C_n + C₄ at a vertex, K_{2,3} blocks, bridges, C_n ⊔ K₂, C_n ⊔ P₃.
- **Orientation.**
  - Case I may use either orientation; both were tested.
  - Case IIa forces A₁ = a, A₀ = v.
  - Case IIi may use either order: Ptolemy on {A₀, A₁, x, y} is symmetric in the anchors.
  - The D5 window uses the anchor swap. Equivalently, it relabels which endpoint of e* is A₀.

### 2.4 Lemma 3.1 (reflection) and Lemma 3.3 (combinatorial)
- **Lemma 3.1.**
  - The reflection x ↦ 2m+3−x fixes a, keeps δ, and flips ε, since ε_{2m+3−x} = −ε_x (checked for all m ≤ 40).
  - If y\* ≥ m+2, then η > 0 strictly at 2..m+2. So η′ < 0 at m+1..2m+1, and y\*′ ≤ m.
  - The **strict** convention (s = + iff η > 0) is essential here, and R43 uses it. With the non-strict convention a
    zero η could block the conclusion. The closed boxes accept η = 0 for either sign.
  - The reflected window has the same local structure: the two end points of the path are joined to a = A₁.
  - My case logic asserts y\*′ ≤ m on every vector, and it never failed (§4.1).
- **Lemma 3.3.**
  - On an odd cycle the number of bichromatic edges is even, so some edge is monochromatic.
  - If the edge types alternated, n would be even. So two adjacent edges have the same type.
  - Two adjacent monochromatic edges give three equal colours (D5).
  - Otherwise a maximal run of ≥ 2 bichromatic edges ends at a monochromatic edge: (bi, bi, mono).
  - The labelling 23..28 / 24..29 gives η ≥ 0 at the first three points and η ≤ 0 at y+1. The sign at y+2 is ≤ 0
    (A/A2) if edge (y+1, y+2) is bichromatic and ≥ 0 (C/C2) if it is monochromatic. I checked this sign by sign,
    including ties.
  - The 13:48 refinement is correct: without three equal colours, the edge (y+1, y+2) must be bichromatic, so only A/A2
    occur.

### 2.5 κ-ranges versus the minimal N (connected and disconnected)

| case | n | minimal N | κ ≤ | certificate κ₁ | ok |
|---|---|---|---|---|---|
| I | ≥ 9 | n+1 ≥ 10 (n for C_n: R39) | 1/8 | 1/7 (R39) | ✓ |
| I | 3, 5, 7 | n+1 | 1/(n−1) | 1/2, 1/4, 1/6 | ✓ (C₃: Lemma 3.6, any κ) |
| IIa | ≥ 9 | n+1 ≥ 10 | 1/8 | 1/8 (L1a–L3b), 1/7 (A, A2, C, C2) | ✓ |
| IIa | 3, 5, 7 | n+1 | 1/(n−1) | 1/2, 1/4, 1/6 | ✓ |
| IIi | ≥ 9 | n+1 ≥ 10 (disconnected), n+2 (connected) | 1/8 | 1/7 (R39 interior, D5) | ✓ |
| IIi | 7 | 9 connected; 8 only for C₇ ⊔ K₂ | 1/7; 1/6 | 1/7; 1/6 (`inner_k1_6`) | ✓ |
| IIi | 5 | 7 connected; 6 only for C₅ ⊔ K₂ | 1/5; 1/4 | 1/5; 1/4 (`m2_disc`) | ✓ |
| IIi | 3 | 5 connected; 4 only for K₃ ⊔ K₂ | 1/3; — | 1/3; R24 | ✓ |

Justifications:
- Connected IIi has N ≥ n + 2: the first edge of a shortest path from C to e* is neither in C nor e*.
- N = n + 1 in IIi forces E(G) = E(C) ∪ {e*}, i.e. G = C ⊔ K₂ plus isolated vertices.
- For K₃ ⊔ K₂ with the frame on K₂, R24's Theorem A needs only (H1)–(H3): triangle inequalities and one Ptolemy
  pairing on {x, y, p, q}. (H_G) implies these. The edge pq need not even be longest there.
- In every e2e placement, κ = 1/(N−2) ≤ κ₁ is asserted. The test graphs include all the extreme cases: C₃+pend,
  C₅+pend, C₇+pend, C₉+pend (κ = κ₁ = 1/8 for L1a–L3b), C₃ ⊔ P₃ (κ = 1/3), C₅ ⊔ P₃ (1/5), C₇ ⊔ P₃ and C₇ ⊔ 2K₂ (1/7),
  C₅ ⊔ K₂ (1/4), C₇ ⊔ K₂ (1/6), and K₃ ⊔ K₂ (→ R24).

### 2.6 Interpolation and the vertex principle
- Each leaf stores one mixture, used by both endpoint certificates, so θ is the same at both ends.
- For fixed (θ, ℓ, M₀), every coefficient of (2.3) is affine in κ, and the slacks do not depend on κ. So the
  interpolated multipliers certify every κ ∈ [0, κ₁], with P = (1−t)P⁰ + tP¹.
- max M = 6, 6, 3, 5, 6, 5 for L1a–L3b. Over all files, M ≤ 1/κ₁ (asserted). Hence λ ∈ Δ(V) for every κ ≤ κ₁; this was
  also asserted directly on V(G) in every e2e placement.
- Every slack is affine in each point's (r, s). UP and LP are bilinear only across distinct points. So P is
  multilinear in (σ_x, δ_x); this was asserted on every one of the 181 endpoint polynomials. The minimum on a box is
  therefore attained at a vertex.

### 2.7 Lemmas 3.5 and 3.6 (new in the 13:48 revision) — verified (`av43_lemmas.py` → `av43_lemmas_output.txt`)
- **Lemma 3.5 (D5 at κ = 0).**
  - c₀ = 3 − Σℓ, so F = 3 + Σℓ_x(σ_x − 1) − Σd.
  - UP gives F ≥ g + h; the difference is identically 0 (sympy).
  - min g over {1,2}⁵ = 1, attained at σ = 1 and at σ₃ = 2. g is multilinear, so this is its minimum on the box.
  - min h on the D5 box = −1. h ≥ −½(δ₂ + δ₄) because |δ₁|, |δ₅| ≤ 1 and δ₂, δ₃, δ₄ ≥ 0.
  - Equality g + h = 0 at the dip δ = (−1, 1, 0, 1, −1), σ = 1.
  - The lemma is a hand proof of an endpoint and is not needed for the theorem.
- **Lemma 3.6 (triangle).** For λ = (N−2, N−2, 1)/(2N−3), F ≡ 0 symbolically in N. So Φ_λ = Σ_far(1 − d_e) ≥ 0 for
  every semimetric with e* longest, with no Ptolemy needed. This also covers K₃ itself (N = 3, no far edges).

### 2.8 Lower bound and the "Tight families" paragraph
- **Lower bound.**
  - L_N = ω(N−2, 1, 1), the triangle regime: 1 ≤ 1 + 1/(N−2).
  - If c has degree 2 and G − c is bipartite, the neighbours of c lie in the same component of G − c (otherwise G
    would be bipartite), and then on opposite sides. So {c} | X | Y has cut weights (N−2, 1, 1).
- **Tight families.**
  - Cut weights (N−2, 1, 1) cut every edge. The small class Z is independent and has exactly two edges, one to each
    big class.
  - In a connected G, Z cannot contain isolated vertices. Z = {c₁, c₂} with two leaves would make G bipartite. So
    Z = {c}, deg c = 2, and G − c is bipartite.
  - For C_{2m+1}+pendant this gives exactly the 2m families F_c (c ≠ a). c = a gives (2m−1, 2, 1), a flattening
    whose value N − 1 is < L_N for m ≥ 2.
  - The collapsed optimum is h = (N−2)/(2N−5), with contact masses (N−2, N−2, 1)/(2N−3) and ratio exactly L_N
    (sympy, `av43_lemmas_output.txt`).

---

## 3. Own exact verifier of every leaf certificate (`av43_poly.py`, `av43_certs.py`, `av43_partA.py` → `av43_partA_output.txt`)

### 3.1 What is checked, per region, leaf and endpoint
1. **Window structure.**
   - For R39's file it is reconstructed from R39 §2.3, since the JSON has no edge lists: interior windows = 5 window
     edges; end windows = 4 inner edges plus the coordinate edges (2, A₁), (2m, A₀).
   - For R43's files it is read from the JSON and compared with §3 of the write-up: IIa windows {2..6, T} with
     coordinate edges (2, A₁), (T, A₁); small windows; closed windows; D5.
2. θ ∈ Δ; ℓ ≥ 0 on exactly the window points; M₀, M₁ ≥ 0; max(M₀, M₁) ≤ 1/κ₁.
3. F(κ) from (2.3) (re-derived in §2.2). Then R = F − Σμ·slack, with every slack written in r, s, d. The rules:
   - μ ≥ 0;
   - U/L/T only on window points;
   - **ME only on declared local inner edges**;
   - **G only on declared coordinate edges with the right anchor**;
   - the distance coefficients of R are constants c_xy ≥ 0;
   - P = R − Σc d contains no distance;
   - P is multilinear in (σ, δ).
4. P is evaluated at **all** vertices of the leaf box in exact integer arithmetic (4096 for 6-point windows). Each
   minimum is ≥ 0 and equals the stored minimum.
5. **Independent construction of the window functional.** For N = N_min, N_min+1, N_min+2, N_min+5, N_min+17 and
   1000, the window functional is built directly from λ ∈ Δ (Σ_{u<v∈S} 4L_N λ_uλ_v d_uv − 1 − Σ_local d − #far,
   without (2.2)/(2.3)). It equals the affine interpolation (1−t)F(0) + tF(κ₁): 540 checks.
6. **Tiling.** The leaf boxes lie in the region box recomputed from the η-pattern and ε, and cover it (exact grid
   refinement).

### 3.2 Results
- **91 leaves, 181 endpoint certificates: ALL CHECKS PASSED.**
  - These are the 90 leaves used by the proof — R39's 14, R43's 6 IIa end windows, D5 (κ₁ = 1/7), the 7 leaves at
    κ₁ = 1/6, the alternative D5 at 1/8, and the small-cycle and C₅ ⊔ K₂ leaves — plus the unused K₃ ⊔ K₂ attempt
    (`r43_small_IIi_m1_disc_certs.json`, κ = 1/2 only; R43 correctly uses R24 instead).
- Every stored minimum agrees, including:
  - R39's R2b: 1/2 and 9771252/35874265;
  - C₃-IIi: 44368/169215 and 2962/33843;
  - C₃-IIa: 48/121 and 3/22;
  - C₅-IIi: 24/23 and 39/115;
  - C₇-IIa: 7/24 and 1603/10692.
  The §3.4 table, Prop 3.2's table (#λ = 6, 3, 2, 3, 6, 5; #multipliers 15/25, 14/23, 18/19, 18/21, 13/21, 24/25) and
  the displayed L2a example (mixture and all 18 multipliers at κ = 0) match the JSON exactly.
- **The IIa certificates use only "1 − s" coordinate slacks**, i.e. edges to A₁ = a, for both ends. If the coordinate
  edge (T, A₁) is replaced by R39's (T, A₀), the certificate is rejected in all six cases (mutation test). The
  certificates therefore really encode the new local structure.

### 3.3 Mutation tests (`av43_mutation.py` → `av43_mutation_output.txt`)
- **78 mutations, 77 rejected.** They cover 6 leaves (IIa L2a, L3b, D5, C₅-IIa y3a, C₅⊔K₂ s++−+−, C₇-I y4a):
  - a multiplier scaled by 1.001 or by 0.999, or dropped;
  - θ shifted;
  - a window weight raised;
  - M₀ shifted by one;
  - one pattern sign flipped;
  - an inner edge dropped, or a chord added as a local edge;
  - the stored minimum changed;
  - a leaf box shrunk (tiling broken);
  - IIa: coordinate edge T–A₁ → T–A₀, and G slack 1−s_T renamed 1−r_T.
- The single "accepted" mutation is vacuous: L3b has no G column, so the renaming changed nothing.

### 3.4 Comparison with the author's verifier (read after the above)
- `r43_verify.py` imports only os/sys/json/itertools/time/fractions/sympy/multiprocessing.
- Its reported minima and counts (PART A 90 leaves, PART C 1250 placements, PART M) agree with mine.
- I found no vacuous assertion of the kind found in R39's verifier (P4 of AUDIT_R39).

---

## 4. Coverage and end-to-end on explicit graphs (own case logic: `av43_cases.py`)

`av43_cases.py` implements the case procedure from the text of R43 §3/§5 only:
1. shortest odd cycle through e* (exact iterative-deepening search over simple paths), else a shortest odd cycle;
2. Case I with R39's table for n ≥ 9 and first-change regions for n ≤ 7;
3. Case IIa with the strict sign convention and the reflection lemma (asserted);
4. Case IIi with Lemma 3.3 (D5 with the anchor swap, else (bi,bi,mono) with the 23/24 labelling), or the closed
   windows for n = 3, 5 up to the dihedral group and the anchor swap;
5. the κ₁ = 1/6 certificates for C₇ ⊔ K₂, the C₅ ⊔ K₂ leaves, and R24 for K₃ ⊔ K₂.

### 4.1 Abstract exhaustive coverage (`av43_coverage.py` → `av43_coverage_output.txt`)
- **What is checked for every δ-sign vector:**
  - a placement exists;
  - the window vertices are distinct and avoid e*;
  - every inner local edge is an edge of G, and every coordinate edge is an edge to the right anchor;
  - the region's closed sign constraints hold at the mapped vertices.
- **Vectors checked:**
  - **Case I and Case IIa**, both Case I orientations: exhaustive for n = 3..19 (Case IIa at n = 19: 2¹⁸ = 262 144
    vectors); 262 144 samples for n = 21.
  - **Case IIi** on C_n ⊔ P₃ and C_n ⊔ K₂: exhaustive for n = 3..17; samples for n = 19.
  - Per family, 2000 extra vectors with zeros (ties), under both tie conventions.
- **Result: all passed.**
  - The reflection lemma's conclusion y\*′ ≤ m held on every vector.
  - The C₇ ⊔ K₂ family uses exactly the five κ₁ = 1/6 certificates.
  - C₅ ⊔ K₂ uses the four `m2_disc` regions.
  - K₃ ⊔ K₂ goes to R24.

### 4.2 FULL n×n functional, exact, on 99 graphs (`av43_e2e.py`, `av43_e2e_extra.py` → `av43_e2e_output.txt`, `av43_e2e_extra_output.txt`)
For every graph, every edge as e*, both Case I orientations, and every δ-sign vector on C (exhaustive up to 2⁹, else
512 samples, plus 64 vectors with ties, both tie conventions), the placement chosen by the case logic is checked as
follows:
- the pattern holds;
- κ ≤ κ₁;
- λ_i ∈ Δ(V(G)) at the actual N;
- local edges are edges of G;
- **for every leaf of the region, the full functional identity holds:**
  - Σθ_iΦ_{λ_i}(d) over all of V(G), with the actual N and L_N, all distances symbolic and d(e*) = 1, minus the
    interpolated multipliers times their slacks (written in G's distance symbols), minus Σ_far(1 − d_e), equals
    P + Σc d;
  - the c are constants ≥ 0, and no distance outside the window survives;
  - P equals (1−t)P⁰ + tP¹ exactly as polynomials. P⁰ and P¹ are the PART A endpoint polynomials, so P ≥ 0 at all
    box vertices.
- For a random subset (90 placements), P was also evaluated directly at all box vertices.

Graphs:
- **Unicyclic:** C_n for n = 3..13, with a pendant, P₃, pendants at two vertices, or a branching tree; C₃, C₅, C₇, C₉
  with a tail up to N = 40 or with three trees; C₁₅ with trees; suns on C₅ and C₉.
- **Chorded odd cycles:** C₇+(0,3); C₉+(0,3), +(0,4), +(0,3)(4,7), +(0,4)+pendant; C₁₁+(0,5), +(0,3); C₁₃+(0,2);
  C₁₃ with 2 chords.
- **Theta graphs:** (2,2,3), (2,3,4), (3,4,4), (2,3,6), (4,5,6), (3,3,8), (2,5,8), and (1,3,4), (1,5,6), (1,7,8),
  (3,5,6), where the longest odd cycle carries a chord.
- **Several odd cycles:** bowtie; C₃–P–C₅; C₃–P–C₉; two C₅ sharing a vertex; Petersen; K₄; K₅; W₅; W₇; the prism
  C₅×K₂.
- **Bipartite plus a degree-2 vertex:** K_{2,3}+c, K_{3,3}+c, grid 3×3 + c.
- **Longest edge on even cycles only:** C_n + C₄ at a vertex (n = 3..11); C₅ + C₆ and C₉ + C₆ at a vertex; C_n +
  K_{2,3} at a vertex; C_n + bridge + K_{2,3}.
- **Disconnected:** C_n ⊔ K₂ (n = 5..11), C₇ ⊔ 2K₂, C_n ⊔ P₃, C₃ ⊔ C₅, C₅ ⊔ C₅, C₇ ⊔ C₄, C₅ ⊔ (C₆+pendant), K₃ ⊔ K₂;
  some with isolated vertices.

Result: **≈ 920 000 classifications and 39 784 distinct (graph, placement, leaf) identities; every one is exact. All
certificate regions occur. ALL CHECKS PASSED.**
- Every region of every file occurs at least once.
- The extra run does not use the C₅ ⊔ K₂ / C₇ ⊔ K₂ leaves, by design; the main run does.
- The main run was repeated after fixing an id()-keyed cache in my own code (§8). The rerun gave identical counts (705 044 classifications, 28 963 identities) and all checks passed.

---

## 5. Adversarial search [num]

### 5.1 End-to-end chain on CAT(0) configurations (`av43_adv.py` → `av43_adv_output.txt`)
Setup:
- 73 graphs (those of §4.2's main list), 9 spaces, 80 configurations each: 52 336 configurations.
- Spaces:
  - ℝ², ℝ³ (Gaussian and 3-cluster);
  - hyperbolic plane (Poincaré disk, stable formula);
  - random metric trees;
  - ℝ × tree;
  - L-optimal collapsed tripods realized in ℝ², ℝ³, H² or a tree, with perturbation 10⁻⁶–0.3. The optimal shape
    h = (N−2)/(2N−5) is derived in §2.8. Plus 'dip' variants: a neighbour of c moved onto the bisector;
  - staircases.
- e* is a longest edge, with random tie-break and random orientation.

Each configuration then goes through the chain:
1. normalization;
2. far lemma if some σ_x ≥ 2: 6 041 configurations; its bound held every time;
3. otherwise the case logic → placement → the leaf containing the true window coordinates (it always existed) → the
   interpolated certificate on the **true** metric.

Results:
- **Signs.** min Φ_θ/Σ_E d = −2.2·10⁻¹⁶, min multiplier slack −9.2·10⁻¹⁶, min far term 0, and min P(σ, δ) =
  −1.7·10⁻¹⁶. These are rounding at exact zeros: tree configurations realize tight families exactly.
- **Identity.** The numeric identity Φ_θ = Σμ·slack + Σ_far(1 − d_e) + Σc d + P holds to 2.1·10⁻¹⁴.
- **Case coverage.** 82 local cases occur: all 14 R39 cases in Case I, all small-cycle regions, IIa L1a–L3b and
  A/A2/C/C2, IIi D5/A/A2 at κ₁ = 1/7 and 1/6, and the C₅ ⊔ K₂ regions.
- **Σ_E d ≤ L_N·C(d) held in every configuration.**
  - C(d) is computed by replicator dynamics plus the certificate's own λ's. Apparent violations would have been
    re-optimized with 20 starts × 30 000 iterations; none survived.
  - Max Σ_E d / C(d) approaches L_N only at the perturbed tripods of the 62 graphs that have a degree-2 vertex c with
    G − c bipartite: gap 9.3·10⁻⁸ (C₃+pendant) to 7.9·10⁻⁵ (C₅ + tail, N = 40).
  - The 11 graphs without such a vertex stay far below L_N: gaps 0.53 (C₃ with three trees) to 3.0 (W₇). These are
    the bowtie, C₃ ⊔ C₅, C₅·C₅, C₃–P–C₅, C₅ ⊔ C₅, K₄, K₅, W₅, Petersen and W₇.
- **Extra graphs** (`av43_adv_extra_output.txt`): the 26 graphs of `av43_e2e_extra.py`, with the longest edge on
  even cycles only, K_{2,3} blocks, θ(1,k,k+1), suns and the prism. 18720 configurations (2101 far lemma).
  - min Φ_θ/Σ_E d = 4·10⁻⁷; min slack −3.3·10⁻¹⁶; min P −2.5·10⁻¹⁶; residual 7·10⁻¹⁵.
  - No violation. The gaps are 5·10⁻⁶–2·10⁻⁵ for graphs with a tight family and ≥ 1.0 for C₃–P–C₉, the suns and the
    prism.

### 5.2 Semimetrics satisfying only (H_G) (`av43_hlp.py` → `av43_hlp_output.txt`)
Setup:
- 22 graphs: unicyclic, chorded, theta, C₅ ⊔ K₂, C₇ ⊔ K₂, C₃ ⊔ P₃, C₅ ⊔ P₃, C₃–P–C₅, bowtie, K₄, Petersen, K_{2,3}+c,
  C₃ ⊔ C₅, C₉+(0,4), and others.
- Fix r_x = d(x, A₀) and s_x = d(x, A₁) for every vertex, and let the remaining d_xy range over the (H_G)-polytope
  (**without** Ptolemy on quadruples not containing e*):
  - triangle and Ptolemy bounds through the anchors;
  - all triangle inequalities among non-anchor triples;
  - d_e ≤ 1 for every edge.
- Two sampling modes:
  - (a) normalized CAT(0)-like samples: perturbed tripods, dips, ℝ², clustered, staircases, trees — 806 samples;
  - (b) adversarial (r, s) at or near the **vertices of the certificate boxes** (σ ∈ {1, 2⁻}, δ ∈ {−1, 0, 1}) or
    uniform, with e* uniform and anchor edges ≤ 1 — 668 feasible samples.

Two tests per sample:
- **Test 1.** HiGHS LP: minimize the applicable interpolated certificate Φ_θ over the polytope. The LP minimum is ≥ 0
  and ≥ P(σ, δ) in every sample: min(Φ_θ − P) = −6.7·10⁻¹⁶, which is rounding.
- **Test 2 (independent of the certificates).** Cutting planes for max_d [Σ_E d − L_N·C(d)]. The cuts come from
  uniform λ on {A₀, A₁, x}, from replicator maxima, and from the exact KKT maximizer over all supports (n ≤ 12). The
  final LP value is an upper bound, and it is **negative in every sample**:
  - largest −9.9·10⁻⁹, at C₃+pendant near the tripod;
  - −3.6·10⁻⁶ to −10⁻⁵ at the C₇/C₉ tripods.
  No candidate counterexample (`av43_hlp_output.txt`, `av43_hlp_box_output.txt`).

---

## 6. Lower bound (`av43_lower.py` → `av43_lower_output.txt`)
- **Method.** Exact enumeration of all 3-colourings, with ω as in GRAPH_TENSORS/R7, on 39 non-bipartite graphs.
- **Graphs with a degree-2 vertex c such that G − c is bipartite.** There are 30, and L(G) = L_N exactly for each:
  - C_n + pendant / P₂ / two pendants / a star (n ≤ 9);
  - paw, bull, cricket, C₅ + 3 pendants;
  - C₇+(0,3), C₉+(0,3), C₉+(0,4);
  - C₅ ⊔ K₂, C₇ ⊔ K₂, K₃ ⊔ K₂;
  - K_{2,3}+c, K_{3,3}+c;
  - five theta graphs.
- **The 9 graphs without such a vertex.** L < L_N for each: net 5 < 81/16; sun C₅ 9 < 289/32; bowtie; C₃ ⊔ C₅;
  C₅·C₅; Petersen 12 < 729/52; K₄; K₅; W₅. This is consistent with Remark 3 (13:48).
- **Corollary G's equality instances.** The new instances (169/24, 289/32, 81/16, 169/24) are confirmed.

---

## 7. Labels and dependence statements
- **[proved].** Justified for:
  - normalization, far lemma, Lemma 1.1, Lemma 2.1 (any graph), Lemma 2.2;
  - the case split with the choice of C (§5), Lemmas 3.1 and 3.3;
  - Lemmas 3.5 and 3.6 and the lower bound.
  The "Tight families" paragraph is correct but explanatory (P4).
- **[computer-assisted, rigorous].** Justified for Propositions 3.2 and 3.4, the small-cycle certificates, the C₅ ⊔ K₂
  and C₇ ⊔ K₂ leaves, and hence Theorems U and G. This audit is a third, independent exact implementation, so §8
  item 2 ("no third-party audit yet") can be updated.
- **[num].** Correctly confined to §7 and to search-only remarks: D5 at κ₁ = 1/5, the K₃ ⊔ K₂ closed-window attempt.
- **Corollaries U and G: [proved — given R1 Thm 2, [E] Thm 4.3 + E-Cor 3.4 + completion; lower bound via (T)].**
  These statements are honest. The upper bound needs exactly:
  - CAT(0) realization of price metrics ([E]);
  - CAT(0) ⇒ Ptolemy (FLS / Reshetnyak), hence (H_G) for every longest edge;
  - Theorem G;
  - C(d) ≤ δ(V) (R1 Thm 2).
  The lower bound τ ≥ L(G) is (T) via GRAPH_TENSORS Thm G1, with the partition giving L(G) ≥ L_N. Theorems U and G
  are statements about finite semimetrics and do not depend on the preprints.
- **Only the title and the "Goal 2" row overstate (P1, P2).** Corollary U itself carries the degree-2 hypothesis.

---

## 8. Files (all in the auditor's working folder), reproduction, and final state

| file | content |
|---|---|
| `av43_poly.py`, `av43_certs.py` | exact polynomial toolkit; JSON loader (window structures reconstructed from the write-ups) |
| `av43_partA.py` → `av43_partA_output.txt` | PART A: every leaf, both endpoints, identity, validity of each slack, vertex minima, tiling, direct-λ functional (§3) |
| `av43_mutation.py` → `av43_mutation_output.txt` | 78 mutations (§3.3) |
| `av43_cases.py` | own implementation of the case logic of R43 §3/§5 |
| `av43_coverage.py` → `av43_coverage_output.txt` | exhaustive abstract coverage (§4.1) |
| `av43_e2e.py`, `av43_e2e_extra.py` → `av43_e2e_output.txt`, `av43_e2e_extra_output.txt` | full-functional identities on 99 graphs (§4.2) |
| `av43_lemmas.py` → `av43_lemmas_output.txt` | Lemma 3.5, Lemma 3.6, far-lemma margin, tripod optimum, reflection identity (§2) |
| `av43_lower.py` → `av43_lower_output.txt` | exact L(G) for 39 graphs (§6) |
| `av43_adv.py` → `av43_adv_output.txt` | CAT(0) end-to-end chain [num] (§5.1) |
| `av43_hlp.py` → `av43_hlp_output.txt` | (H_G)-only LP tests [num] (§5.2) |
| `R43_snapshot_c4aa21da.md`, `R43_snapshot_c7f0a8c1.md` | the two R43 versions seen during the audit |

Run with `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 python3 -I
<script>` from the auditor's working folder. `av43_e2e.py [budget] [n_direct]`, `av43_adv.py [configs per space] [graph
filter]` (4 workers, `AV_PROCS`), `av43_coverage.py [exhaustive limit]`, `av43_hlp.py [samples]` (one process).

**Own-code incident (not an R43 issue).** The first version of `av43_cases.py` cached cycles under `id(G)`. A freed
graph's id can be reused, so the cache could return a stale cycle. My first `av43_adv.py` run caught this with an
assertion: `check_cycle` rejected a stale cycle. I fixed it by storing the cache on the graph object, and reran the
coverage, the main e2e and the numerical runs. Both e2e runs had kept all graphs alive, so they were not affected.

**Final state (14:09 UTC).**
- `R43_unicyclic.md`: md5 `c7f0a8c154a107d15185fc614fcd42ed`, mtime 13:48:24, 37 758 bytes. This is the revision
  audited.
- Certificate files: unchanged since 13:17 (`r43_*certs*.json`) and 08:48 (`r39_certs.json`).
- If R43 changes again, the certificate and coverage checks of §3–§5 remain valid as long as the JSON files are
  unchanged. Only the textual items P1–P5 would need re-reading.
