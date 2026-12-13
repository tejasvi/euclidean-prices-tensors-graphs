# R43 — Σ_E d ≤ L_N·C(d) for unicyclic graphs with an odd cycle, hence τ(G) = |E| − 1 + 1/(4(|E|−2)) when the odd cycle has a vertex of degree 2 (Corollary U), and an upper bound for every non-bipartite graph (Theorem G)

(Shipped copy: the title and the "Goal 2" row of §0 were corrected after the audit, items P1 and P2 of audit/AUDIT_R43.md; nothing else changed.)

Date: 2026-11-29. Labels (as in R39):
- [proved]: complete elementary proof, given here;
- [computer-assisted, rigorous]: a finite computation in **exact rational arithmetic**, checked by two independent
  implementations (the search-side exact check, and the independent sympy/fractions verifier `r43_verify.py`, which
  shares no code with the search); no floating point enters any accepted check;
- [proved — given cited inputs]: rests on R1 Thm 2 and [E] Thm 4.3 + E-Cor 3.4 + completion (unrefereed preprints)
  for upper bounds, and on (T) for lower bounds;
- [num]: floating-point evidence only;
- [open].

Scripts `r43_*.py`, outputs `r43_*_output.txt`, certificates `r43_*certs*.json` (and R39's
`r39_certs.json`, used unchanged). Run with `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I
<script>` (≤ 6 workers). No existing file was modified.

Notation: N = |E(G)|, **L_N := N − 1 + 1/(4(N−2)) = (2N−3)²/(4(N−2)) = ω(N−2, 1, 1)**, κ := 1/(N−2).

## 0. Summary

| statement | status |
|---|---|
| **Theorem U.** Let G be a unicyclic graph whose cycle is odd (trees of any shape attached anywhere), N = \|E(G)\|. Every semimetric d on V(G) that satisfies the triangle inequality and Ptolemy's inequality on the quadruples containing one longest edge e* of G (hypothesis (H_G), §1) satisfies Σ_E d ≤ L_N·C(d). In particular this holds for any \|V(G)\| points of a CAT(0) space | **[computer-assisted, rigorous], uniform in the cycle length and in the trees.** Elementary reductions (§2–§4) [proved]. Finite computation: R39's 14 window certificates (unchanged) + **7 new window certificates** (cycle length ≥ 9) + 55 full-window leaves for the cycle lengths 3, 5, 7; all uniform in κ = 1/(N−2) |
| **Corollary U (= Conjecture U of GRAPH_TENSORS).** If G is connected, unicyclic, its cycle is odd and has a vertex of degree 2, then **τ(G) = L(G) = N − 1 + 1/(4(N−2))** | [proved — given R1 Thm 2, [E] Thm 4.3 + E-Cor 3.4 + completion; the lower bound uses (T)] |
| Goal 1: **C_{2m+1} + one pendant edge, every m ≥ 2**: τ = 2m + 1 + 1/(8m) = (4m+1)²/(8m) (81/16, 169/24, 289/32, 441/40, …) | special case. For m ≥ 4 the proof is R39's 14 certificates (longest edge on the cycle) plus **6 new end-window certificates** (pendant edge longest); m = 2, 3 full windows |
| Goal 2: pendant paths, several pendant trees, all unicyclic graphs on ≤ 8 or 9 vertices | Theorem U applies to all with an odd cycle; τ = L_N only for those satisfying Corollary U's hypothesis (an odd cycle with a vertex of degree 2), e.g. not the net (τ = 5 < 81/16 = L_6); even-cycle unicyclic graphs are bipartite |
| Goal 3: C₇ + pendant (m = 3, 8 points) and C₉ + pendant (m = 4) | special cases; in addition the **full n×n functional** of these graphs (and of many others) is checked exactly against the interpolated certificates (verifier PART C) |
| **Theorem G (every non-bipartite graph).** For every graph G containing an odd cycle (connected or not), every d satisfying (H_G) has Σ_E d ≤ L_N·C(d) | [computer-assisted, rigorous]: same certificates (§5); the two disconnected graphs C₅ ⊔ K₂, C₇ ⊔ K₂ need 13 more leaves; K₃ is R7 Thm T and K₃ ⊔ K₂ is R24 |
| **Corollary G.** τ(G) ≤ \|E\| − 1 + 1/(4(\|E\|−2)) for every non-bipartite graph G, with equality τ = L(G) whenever G has a vertex c of degree 2 such that G − c is bipartite. New instances: C₇ + chord (0,3) (169/24), C₉ + chord (0,3) or (0,4) (289/32), C₅ ⊔ K₂ (81/16), C₇ ⊔ K₂ (169/24), K_{2,3} plus a degree-2 vertex, C₅ and C₄ glued along an edge, … — including four graphs of the certified-gap list of GRAPH_TENSORS (C₇+chord(0,3), C₉+chord(0,3), C₉+chord(0,4), C₅⊔K₂) besides the unicyclic ones | [proved — given cited inputs] |
| **Localization Lemma for any graph** (§2.3): R39's Lemma 2.1 holds verbatim with κ = 1/(N−2), the edges outside the window (tree edges, chords, other components) being "far" edges bounded by 1. So the localized functional depends on G only through κ and the local edges | [proved] |
| **Case split by the position of the longest edge** (§3): on the cycle (Case I: R39 verbatim); a tree edge touching the cycle (Case IIa: reflection ⇒ only left-end windows); a tree edge away from the cycle (Case IIi: on an odd cycle either (bi, bi, mono) or (mono, mono)) | [proved] (coverage also checked exhaustively on sign vectors, verifier PART B: m ≤ 10, n ≤ 19) |
| Independent verification (`r43_verify.py` → `r43_verify_output.txt`) | **ALL CHECKS PASSED**: PART A 90 leaf certificates (R39's 14 re-verified, minima equal to R39's table), PART B coverage, PART C 1250 placements of the full functional on explicit graphs, PART M 36/36 mutations rejected; all searches reproduced deterministically |
| End-to-end chain on CAT(0) configurations (ℝ², ℝ³, trees, ℝ × tree, H², perturbed optimal tripods), 20 unicyclic and 12 general graphs, ≈ 19 000 configurations | [num] (§7): every certificate ≥ 0 on true metrics, every hypothesis term ≥ 0; max Σ_E d/C(d) approaches L_N only at perturbed collapsed tripods |
| Counterexample? | **None.** The metric relaxation exceeds L for C₇+pendant etc. (GRAPH_TENSORS), but the CAT(0) value is L |

**What made this possible.** Three observations on top of R39:
1. **The localized functional does not see the trees** (§2.3). After normalizing a longest edge *of G* to 1, every edge
   of G is ≤ 1, and R39's window functional F changes only through κ: the constant c₀ = n_int + n_coord − 2 − M₀ − M₁
   + κM₀M₁ is the same for every graph, with κ = 1/(N−2) in place of 1/(2m−1). A pendant tree behaves *locally*
   exactly like extra cycle edges — this is the mechanism behind Conjecture U. Consequently R39's 14 certificates
   (proved for all κ ∈ [0, 1/7]) settle, verbatim, every configuration whose longest edge lies on an odd cycle of
   length ≥ 9 — for every graph containing that cycle.
2. **If the longest edge is a tree edge**, take it as the frame. If it touches the cycle at a (Case IIa), the cycle is
   a path a → a, the staircase structure of R39 survives with η = + at the start and η = − at the end, and the
   reflection of the cycle fixing a puts the first sign change in the left half: only 6 new end windows are needed.
   If it does not touch the cycle (Case IIi), there are no coordinate edges at all, and on any odd cycle either three
   consecutive edges read (bichromatic, bichromatic, monochromatic) — R39's interior windows apply — or two
   consecutive edges are monochromatic — one new 5-point window "D5" applies.
3. **Small cycles** (3, 5, 7) have full windows; certificates at κ = 0 and κ = κ_max with a shared mixture interpolate
   to every number of tree edges.

## 1. Setting

G is a finite graph with N edges, V = V(G). For a semimetric d on V, C(d) := 2 max_{λ∈Δ(V)} λᵀDλ, and for λ ∈ Δ(V)

  Φ_λ(d) := Σ_{u<v} 4L_N λ_uλ_v d_uv − Σ_{uv∈E} d_uv.

**Lemma 1.1 (mixtures; R37/R39) [proved].** If Σ_i θ_iΦ_{λ_i}(d) ≥ 0 for some θ ∈ Δ and λ_i ∈ Δ(V), then
Σ_E d ≤ L_N·C(d). (Some Φ_{λ_i}(d) ≥ 0, and Σ_{u<v}4L_Nλ_uλ_v d_uv = 2L_N λᵀDλ ≤ L_N·C(d).)

**Hypothesis (H_G).** d is a semimetric on V (triangle inequality), and for one longest edge e* = {A₀, A₁} of G
(d(e*) = max_E d), Ptolemy's inequality holds on every quadruple {A₀, A₁, x, y} in all three pairings. CAT(0) ⇒
Ptolemaic (R37 Lemma 1.2, Foertsch–Lytchak–Schroeder), so CAT(0) configurations satisfy (H_G) for every choice of e*.

**Lower bound [proved].** L_N = ω(N−2, 1, 1) (triangle regime: 1/1 ≤ 1/1 + 1/(N−2)). If G has a vertex c of degree 2
such that G − c is bipartite and G is not, the 3-partition {c} | X | Y (X, Y the colour classes of G − c, the two
neighbours of c necessarily in different classes) cuts every edge with cut weights (N−2, 1, 1), so L(G) ≥ L_N. For a
unicyclic graph whose odd cycle has a vertex c of degree 2, G − c is a tree.

**Tight families [proved].** A 3-partition with cut weights (N−2, 1, 1) cuts every edge, and its small class is an
independent set with exactly two edges, one to each big class; in a connected non-bipartite G it is a single vertex c
of degree 2 with G − c bipartite. For G = C_{2m+1} + a pendant edge av these are exactly the 2m families F_c, c ∈ C ∖ {a}:
c alone, the cycle path c+1, …, c−1 alternating between the classes X, Y, and the leaf v in the class opposite to a
(c = a gives cut weights (2m−1, 2, 1), not in the triangle regime for m ≥ 2; the leaf alone gives a flattening). Contact
masses (N−2, N−2, 1)/(2N−3), collapsed optimal shape d_XY : d_Xc : d_Yc = (2N−5) : (N−2) : (N−2). In every F_c all
edges except the two at c join X and Y and are the longest edges, so **the pendant edge is a longest edge on every tight
family** — the normalization must allow it (Case IIa below). Conversely, a pendant edge outside the window is bounded by 1
and has length exactly 1 on F_c: the pendant never needs to enter the window (Lemma 2.1).

## 2. Normalization, far lemma, localization

### 2.1 Normalization and coordinates [proved]

Fix a longest edge e* = {A₀, A₁} (the orientation is fixed per case in §3). If d(e*) = 0 every edge has length 0 and
the claim is trivial. Otherwise scale d(e*) = 1 (both sides are 1-homogeneous, (H_G) is scale invariant). Then

  **every edge of G has length ≤ 1** (max-edge inequalities).

For x ∉ e*: r_x = d(x, A₀), s_x = d(x, A₁), σ_x = r_x + s_x ≥ 1, δ_x = r_x − s_x ∈ [−1, 1] (triangle inequalities).

### 2.2 Far lemma [proved]

If σ_x ≥ 2 for some x ∉ e*, uniform weights on {A₀, A₁, x} give C(d) ≥ (4/9)(1 + σ_x) ≥ 4/3, while Σ_E d ≤ N ≤
(4/3)L_N (because L_N ≥ N − 1 ≥ 3N/4 for N ≥ 4). So it remains to treat the **near region** σ_x ∈ [1, 2] for all x.
(N ≥ 4 in every case below; N = 3 is K₃.)

### 2.3 Window λ's and the Localization Lemma [proved]

A *window* W is a set of vertices outside e*. A *local edge set* consists of e*, some edges of G inside W ("inner",
n_int of them) and some edges of G between W and {A₀, A₁} ("coordinate", n_coord of them). Every other edge of G is
*far*: there are N − 1 − n_int − n_coord of them. Window λ's are

  λ = ℓ/(2N−3),  ℓ_x ≥ 0 (x ∈ W) fixed,  ℓ_{A₀} = (N−2) − M₀,  ℓ_{A₁} = (N−2) − M₁,  Σ_W ℓ = M₀ + M₁ + 1,   (2.1)

so Σλ = 1, supp λ ⊆ {A₀, A₁} ∪ W, and λ ∈ Δ(V) iff M₀, M₁ ≤ N − 2 = 1/κ. Since 4L_N/(2N−3)² = 1/(N−2) = κ,

  K_{A₀A₁} = 1/κ − M₀ − M₁ + κM₀M₁,  K_{A₀x} = (1 − κM₀)ℓ_x,  K_{A₁x} = (1 − κM₁)ℓ_x,  K_xy = κℓ_xℓ_y.   (2.2)

**Lemma 2.1 (Localization, any graph).** Under the normalization, Φ_λ(d) ≥ F(d) with

  F := c₀ + Σ_{x∈W} [(1 − κM₀)ℓ_x − e₀ₓ] r_x + [(1 − κM₁)ℓ_x − e₁ₓ] s_x + Σ_{x<y∈W} [κℓ_xℓ_y − e_xy] d_xy,
  c₀ := n_int + n_coord − 2 − M₀ − M₁ + κM₀M₁,   (2.3)

e = 1 on local edges, 0 otherwise. More precisely Φ_λ(d) = F(d) + Σ_{far e}(1 − d_e).

*Proof.* Σ_{u<v}K_uv d_uv involves only pairs inside {A₀, A₁} ∪ W. Split Σ_E d into d(e*) = 1, the local edges and the
far edges: Φ_λ = Σ K d − 1 − Σ_local d − (N − 1 − n_int − n_coord) + Σ_far (1 − d_e). Insert (2.2) and N − 2 = 1/κ:
K_{A₀A₁} − 1 − (N − 1 − n_int − n_coord) = c₀. ∎

So **F depends on G only through κ and the local edges** — not on the trees, the chords or other components, nor on
any vertex outside W. With N = 2m+1 (G = C_{2m+1}) this is R39's (2.3); for every other N it is the same formula with
κ = 1/(N−2). A tree edge on a tight configuration joins the two big classes and has length exactly 1, so the far
bound loses nothing there — the reason why trees behave like extra cycle edges.

### 2.4 Certificates, vertex principle, κ-interpolation [proved]

As in R39 §2.4: a certificate at κ is F(κ) = P + Σ_b μ_b·(slack of b) + Σ_{x<y∈W} c_xy d_xy with μ, c ≥ 0, where the
valid inequalities b are, for window pairs x, y: U0 = r_x + r_y, U1 = s_x + s_y (triangle), UP = r_x s_y + s_x r_y
(Ptolemy on {A₀, A₁, x, y}) as upper bounds of d_xy; L0± = ±(r_x − r_y), L1± = ±(s_x − s_y), LP± = ±(r_x s_y − s_x r_y)
as lower bounds; inner triangle inequalities among W; max-edge 1 − d_e ≥ 0 for inner local edges; 1 − r_x ≥ 0
(resp. 1 − s_x ≥ 0) for coordinate edges to A₀ (resp. A₁). All hold under (H_G) and the normalization. P is
multilinear in (σ_x, δ_x)_{x∈W} (products only of coordinates of different points), so P ≥ 0 on a box iff P ≥ 0 at
its vertices (R24 Lemma 2.1).

**Lemma 2.2 (R39 Lemma 2.2).** For fixed window weights and a fixed mixture θ, F is affine in κ. If certificates exist
at κ = 0 and κ = κ₁ with P⁰, P¹ ≥ 0 on a box, the interpolated multipliers give a certificate at every κ ∈ [0, κ₁].
All mixtures below have M₀, M₁ ≤ 1/κ₁, hence λ_i ∈ Δ(V) whenever κ ≤ κ₁.

## 3. The case split by the position of the longest edge

Let C be an odd cycle of G (for unicyclic G: the cycle), n = |C| = 2m + 1. Exactly one of the following holds for e*
(for unicyclic G a non-cycle edge has at most one endpoint on C):
- **Case I**: e* ∈ E(C);
- **Case IIa** ("anchor"): e* = {a, v} with a ∈ C, v ∉ C — frame A₁ := a, A₀ := v;
- **Case IIi** ("inner"): e* ∩ V(C) = ∅ — frame (A₀, A₁) = e* in either order.

In all cases the window consists of vertices of C; edges of C between window vertices (and the cycle edges from window
vertices to an anchor on C) may be local; everything else is far.

### 3.1 Case I: R39 verbatim [proved, given R39's certificates]

Label C as ℤ_n with e* = 01 (A₀ = 0, A₁ = 1) and positions 1, 2, …, 2m, 2m+1 along 1, 2, …, 2m, 0. For n ≥ 9 the
first-sign-change coverage of R39 §2.3 (14 cases, windows of 6 points of C) and R39's certificates apply without any
change: by Lemma 2.1 the localized functional of a window is R39's F at κ = 1/(N−2) ≤ 1/(n−2) ≤ 1/7, and R39's mixtures
have M₀, M₁ ≤ 7 ≤ N − 2. Trees at any vertex, including 0, 1 and window vertices, are far edges.

For n ∈ {3, 5, 7} the window is all of C ∖ e* (positions 2..2m, inner edges (x, x+1), coordinate edges 1–2 and
2m–0), the regions are R39 §4's first-sign-change regions, and new κ-uniform certificates on [0, 1/(n−1)] (i.e.
N ≥ n + 1; N = n is the pure cycle, R39/R37, or K₃) are given in §3.4.

### 3.2 Case IIa: the longest edge is a tree edge at a cycle vertex a

**Positions.** Walk around C from a: positions 1, 2, …, 2m+1, 2m+2 are a, a+1, …, a+2m, a; the inner positions are
2..2m+1 (T := 2m+1 is the other neighbour of a). With ε_x = (−1)^{x+1} and η_x := ε_xδ_x:

  η₁ = ε₁·δ_a = +1,  η_{2m+2} = ε_{2m+2}·δ_a = −1   (δ_a = d(a, v) − d(a, a) = 1).

So the sign sequence starts with + and ends with −, as in R39 (where the ends are the two different anchors). The
tight families F_c (c ∈ C ∖ {a}, the big classes at the anchors, v in the class opposite a) are R39's staircases with
the step at c.

**Windows.** Interior windows y\*−2, …, y\*+3 (4 ≤ y\* ≤ m+1): the local functional is R39's interior one (5 inner
edges; a coordinate edge 2–a is declared far when the window contains position 2), so R39's A, A2, C, C2 apply verbatim.
Left windows W_L = {2, 3, 4, 5, 6, T}: inner edges 23, 34, 45, 56, coordinate edges 2–a and T–a (**both to A₁**; in
R39's left window the last point is joined to A₀ instead — so new certificates are needed). Patterns: R39's L1a–L3b.
For m ≥ 4, T ≥ 9 is not adjacent to 6 and the interior windows never contain T.

**Lemma 3.1 (reflection) [proved].** Put s_x = + iff η_x > 0 (x = 2..2m+1), s₁ = +, s_{2m+2} = −, and y\* = min{y :
s_{y+1} = −}. The reflection of C fixing a (positions x ↦ 2m+3−x) maps η to η′_{x′} = −η_{2m+3−x′} (δ is unchanged,
ε changes sign since 2m+3 is odd). If y\* ≥ m+2 then η_x > 0 for x = 2..m+2, so η′ < 0 at the positions m+1..2m+1 and
the reflected configuration has y\*′ ≤ m. ∎

The reflection relabels the window: the reflected window has the same local structure (the coordinate edges of both
end points of the path go to a), and trees anywhere are far. So with Lemma 3.1 every configuration falls into an
interior case (4 ≤ y\* ≤ m+1) or a left case (y\* ≤ 3) — never a right-end case. (The closed constraints of the
cases are satisfied for the strict convention, R39's certificates use closed boxes.) Coverage checked exhaustively
for m = 4..9 (PART B).

**Proposition 3.2 [computer-assisted, rigorous].** For each of L1a, L1b, L2a, L2b, L3a, L3b on W_L there is one
rational mixture with M₀, M₁ ≤ 8 and exact certificates at κ = 0 and κ = 1/8 on the whole case box, P ≥ 0 at all 4096
vertices (`r43_caseII_certs_k1_8.json`, log `r43_caseII_search_k1_8_output.txt`, table `r43_tables_output.txt`):

| case | η-pattern | #λ | #multipliers κ=0 / 1/8 | min vertex value κ=0 / 1/8 |
|---|---|---|---|---|
| L1a | 2:− 3:− | 6 | 15 / 25 | 0 / 0 |
| L1b | 2:− 3:+ | 3 | 14 / 23 | 0 / 0 |
| L2a | 2:+ 3:− 4:− | 2 | 18 / 19 | 0 / 0 |
| L2b | 2:+ 3:− 4:+ | 3 | 18 / 21 | 0 / 0 |
| L3a | 2:+ 3:+ 4:− 5:− | 6 | 13 / 21 | 0 / 0 |
| L3b | 2:+ 3:+ 4:− 5:+ | 5 | 24 / 25 | 0 / 0 |

For n ≥ 9 Case IIa has N ≥ n + 1 ≥ 10, so κ ≤ 1/8. Example (L2a, mixture 5/21·(1,1,0,0,0,2; M₀=3) +
16/21·(1,1,2,2,1,0; M₀=3), weights in the order 2,3,4,5,6,T): at κ = 0 the multipliers are U0(23) 17/18, UP(24) 1/9,
L1+(24) 1/9, UP(25) 1/18, U1(34) 5/7, UP(34) 2/7, UP(35) 1/18, U0(45) 11/126, U1(45) 11/126, UP(45) 52/63,
U0(4T) 3/14, L1−(4T) 3/14, U0(56) 1/2, U1(56) 1/2, U0(6T) 11/42, L1−(6T) 11/42, T(23 via 5) 1/18, 1 − s_T 1/21.

For n ∈ {3, 5, 7}: full window (positions 2..2m+1, inner edges (x, x+1), coordinate edges 2–a, (2m+1)–a), all
first-sign-change regions (no reflection needed), κ ∈ [0, 1/(n−1)] (§3.4).

### 3.3 Case IIi: the longest edge is a tree edge away from the cycle

Now no window vertex is joined to an anchor by a local edge (an edge from a cycle vertex to A₀ or A₁, if any, is
declared far), so the localized functional of a window of consecutive cycle vertices is R39's interior one, and it is
symmetric under exchanging A₀ and A₁ (both orders of e* are admissible frames).

**Lemma 3.3 (combinatorial) [proved].** Colour every vertex of the odd cycle C by the sign of δ (ties arbitrarily);
call an edge of C monochromatic or bichromatic. Then either some three consecutive vertices have the same colour, or,
in some direction, three consecutive edges read (bichromatic, bichromatic, monochromatic).
*Proof.* The number of bichromatic edges is even, so the number of monochromatic edges is odd, hence ≥ 1. If no two
monochromatic edges are adjacent and no two bichromatic edges are adjacent, the edge types alternate, impossible on an
odd cycle. Two adjacent monochromatic edges give three equal colours. Otherwise a maximal run of ≥ 2 bichromatic edges
is followed by a monochromatic edge. ∎

- three equal colours at y−1, y, y+1: swap the anchors if the colour is −; the window D5 = {y−2, …, y+2} with
  δ ≥ 0 at the middle three.
- otherwise (no three equal colours), (bi, bi, mono) at the edges (y−2, y−1), (y−1, y), (y, y+1), and the next edge
  (y+1, y+2) is bichromatic: label the six vertices y−2..y+3 by 23..28 if δ_{y−2} ≥ 0, else by 24..29; then η = εδ is
  + at the first three and − at y+1, y+2 — R39's case A (resp. A2) applies (κ ≤ 1/7 required). (C and C2 contain two
  adjacent monochromatic edges and are never needed here; PART B allows them anyway.)

**Proposition 3.4 [computer-assisted, rigorous].** D5 has one mixture with M₀, M₁ ≤ 7 and exact certificates at κ = 0
and κ = 1/7 (P ≥ 0 at all 1024 vertices; minima 0 / 0; `r43_inner_certs_k1_7.json`, log `r43_inner_k1_7_output.txt`).
D5 contains a locally tight family — R39's *dip* (both neighbours of the defect at the same anchor, defect on the
bisector) — hence the zero minima. With the same candidate λ's the joint LP for D5 has t\* ≈ −0.0095 at κ₁ = 1/5 at
every depth ≤ 3 (search only, not a proof that no certificate exists), and closes on one box at κ₁ = 1/6, 1/7, 1/8.

**Lemma 3.5 (the κ → 0 limit of D5, by hand) [proved].** At κ = 0, (2.3) for D5 (n_int = 4, no coordinate edges) reads
F = 3 + Σ_x ℓ_x(σ_x − 1) − (d₁₂ + d₂₃ + d₃₄ + d₄₅). Take ℓ = (1, 2, 1, 2, 1) (any M₀). By UP for the four edges,
F ≥ g(σ) + h(δ) with g = 3 + Σℓ_x(σ_x − 1) − ½(σ₁σ₂ + σ₂σ₃ + σ₃σ₄ + σ₄σ₅) and h = ½(δ₁δ₂ + δ₂δ₃ + δ₃δ₄ + δ₄δ₅). On the
D5 box (δ₂, δ₃, δ₄ ≥ 0), h ≥ −½(δ₂ + δ₄) ≥ −1, and g is multilinear with minimum 1 over σ ∈ {1, 2}⁵ (32 values, e.g.
g = 1 at σ = 1 and at σ₃ = 2, all others 1). Hence F ≥ 0. Equality at the dip: δ = (−1, 1, 0, 1, −1), σ = 1. ∎
(For κ > 0 the window weights shrink the anchor coefficients and the certificate needs lower bounds and triangle
inequalities; the κ = 1/7 endpoint uses 13 multipliers.)

For n ≥ 7 Case IIi has N ≥ n + 2 ≥ 9 when G is connected (the path from C to e* contains an edge with one endpoint on
C, which is neither in C nor e*), so κ ≤ 1/7. For n ∈ {3, 5}: closed window (all of C, n inner edges), regions = δ-sign
classes up to rotation, reflection and anchor swap, κ ∈ [0, 1/n] (§3.4).

### 3.4 Small cycles [computer-assisted, rigorous]

All κ-uniform (shared mixture at κ = 0 and κ_max), all exact, files `r43_small_<case>_m<m>_certs.json`, logs
`r43_small_<case>_m<m>_output.txt`:

| cycle | case | window | κ range (N ≥) | regions | leaves | regions with min 0 | positive minima κ=0 / κ_max |
|---|---|---|---|---|---|---|---|
| C₃ | I | {2} (coordinate edges to both anchors) | [0, 1/2] (4) | 2 | 2 | 2 (F ≡ 0: one λ, no multiplier) | — |
| C₃ | IIa | {2, 3} | [0, 1/2] (4) | 4 | 4 | 3 | 48/121 / 3/22 |
| C₃ | IIi | closed {1, 2, 3} | [0, 1/3] (5) | 2 | 5 | 1 | 44368/169215 / 2962/33843 |
| C₅ | I | {2, 3, 4} | [0, 1/4] (6) | 6 | 6 | 4 | 4/15 / 2/15, 4/15 / 1/15 |
| C₅ | IIa | {2, …, 5} | [0, 1/4] (6) | 8 | 12 | 5 | 5/18 / 5/36, … |
| C₅ | IIi | closed {1, …, 5} | [0, 1/5] (7) | 4 | 4 | 1 | 24/23 / 39/115, … |
| C₇ | I | {2, …, 6} | [0, 1/6] (8) | 10 | 10 | 6 | 2/7 / 4/21, … |
| C₇ | IIa | {2, …, 7} | [0, 1/6] (8) | 12 | 12 | 7 | 7/24 / 1603/10692, … |
| C₇ | IIi | R39 interior + D5 | [0, 1/7] (9) | — | — | — | — |

**Lemma 3.6 (triangle, Case I, by hand) [proved].** If a longest edge A₀A₁ of G lies on a triangle A₀A₁c, the face
vector λ = ((N−2), (N−2), 1)/(2N−3) on (A₀, A₁, c) gives F ≡ 0 in (2.3) (n_int = 0, n_coord = 2, M₀ = M₁ = 0, both
coefficients (1 − 0)·1 − 1 = 0), i.e. Φ_λ(d) = Σ_far(1 − d_e) ≥ 0 for **every** semimetric — no Ptolemy needed. This is
what the C₃ Case I "certificates" are (one λ, no multiplier).

Regions without a (real or local) tight family have positive margins. The C₃ searches (all three cases), C₅-IIi and
C₅ ⊔ K₂ use window λ's with free anchor splits M₀ (`R43_FREE=1`): with M₀ forced by a sign pattern the C₅-IIi LP has
t\* < 0 in the region where all δ ≥ 0 (every candidate then has M₀ = 0); this is a statement about the search only.

**The graphs of Goals 1 and 3 explicitly.** C₅ + pendant (N = 6, κ = 1/4): Case I 6 boxes, Case IIa 12 boxes — a
second proof after R30 (whose frame is the pair {0,5}). C₇ + pendant (N = 8, κ = 1/6): Case I 10 boxes, Case IIa 12
boxes (Case IIi cannot occur). C₉ + pendant (N = 10, κ = 1/8) and every C_{2m+1} + pendant with m ≥ 4: Case I = R39's 14
cases, Case IIa = R39's A, A2, C, C2 + L1a–L3b. The exact identity with the full functional of C₇ + pendant (Case I and
IIa, every leaf, four tree configurations) and of C₉, C₁₁, C₁₅, C₂₃ + pendant (all R39 cases at extreme window
positions, pendant at a, 0, 1) is part of verifier PART C.

## 4. Proof of Theorem U

Let G be unicyclic with odd cycle C (n = 2m+1), N ≥ n. If G = C, Theorem U is R39 Theorem A (n ≥ 5) or the triangle
inequality case of K₃ (R7 Thm T). Otherwise N ≥ n + 1.
1. Choose a longest edge e*; normalize (§2.1); far lemma (§2.2) if some σ_x ≥ 2.
2. Case I (e* ∈ C): n ≥ 9 — R39's case and certificate (κ ≤ 1/7); n ≤ 7 — §3.4 (κ ≤ 1/(n−1) since N ≥ n + 1).
   Case IIa: n ≥ 9 — Lemma 3.1, then R39's interior certificates or Proposition 3.2 (κ ≤ 1/8); n ≤ 7 — §3.4.
   Case IIi: n ≥ 7 — Lemma 3.3, then R39's interior certificates or Proposition 3.4 (κ ≤ 1/7); n ≤ 5 — §3.4.
3. Lemma 2.2 interpolates the certificate at κ = 1/(N−2); its box contains the window coordinates; every multiplier
   term is ≥ 0 under (H_G) and the normalization; so F ≥ 0.
4. Lemma 2.1: Σθ_iΦ_{λ_i}(d) = F + Σ_far(1 − d_e) ≥ 0, with λ_i ∈ Δ(V). Lemma 1.1. ∎

*Corollary U.* Upper bound: at every spectral point the price metric is realized in a CAT(0) space ([E] Thm 4.3 +
E-Cor 3.4 + completion), hence satisfies (H_G) (Ptolemy), and R1 Thm 2 gives Σ_E d ≤ L_N·C(d) ≤ L_N·δ(V). Lower bound:
§1 (partition) and GRAPH_TENSORS Thm G1 via (T). ∎

## 5. Theorem G: every non-bipartite graph

Let G contain an odd cycle, N = |E(G)|, e* a longest edge (in the configuration). Choose C:
- if e* lies on an odd cycle, C := a shortest odd cycle through e* — Case I;
- otherwise C := a shortest odd cycle of G. Then e* has at most one endpoint on C: a chord of an odd cycle splits it
  into two cycles through the chord, one of them odd. So Case IIa or IIi.

Nothing in §2–§3 uses that the vertices of C have degree 2 or that G − E(C) is a forest: chords of C, edges between
cycle vertices and the anchors, other cycles and other components are far edges, bounded by 1 because e* is a longest
edge of G (Lemma 2.1); the coverage arguments only look at the δ-signs along C. The κ-ranges hold:
- Case I: N ≥ n, and N = n only for G = C_n (+ isolated vertices): R39 / K₃;
- Case IIa: N ≥ n + 1 (≥ 10 for n ≥ 9);
- Case IIi: N ≥ n + 2 if e* is connected to C; otherwise N ≥ n + 1, with equality exactly for G = C ⊔ K₂ (+ isolated
  vertices). For n ≥ 9, N ≥ 10 suffices. The three exceptions: **K₃ ⊔ K₂** is R24's Theorem A (same frame, same
  hypothesis); **C₅ ⊔ K₂** (κ = 1/4): closed window, 4 classes, 6 leaves on [0, 1/4] (`r43_small_IIi_m2_disc_certs.json`);
  **C₇ ⊔ K₂** (κ = 1/6): D5 and R39-type interior windows A, C, A2, C2 recomputed on [0, 1/6] (7 leaves,
  `r43_inner_certs_k1_6.json`, logs `r43_inner_k1_6_output.txt`, `r43_inner_k1_6_D5_output.txt`) [computer-assisted,
  rigorous].

**Theorem G [computer-assisted, rigorous].** Every semimetric on V(G) satisfying (H_G) has Σ_E d ≤ L_N·C(d), for every
graph G with an odd cycle. **Corollary G [proved — given cited inputs].** τ(G) ≤ N − 1 + 1/(4(N−2)) for every
non-bipartite G, with τ(G) = L(G) = N − 1 + 1/(4(N−2)) whenever G has a vertex c of degree 2 with G − c bipartite (§1).

Remarks.
1. Subadditivity over C and the remaining N − n edges only gives τ(G) ≤ τ(C_n) + (N − n) = N − 1 + 1/(4(n−2)); Theorem G
   replaces 1/(4(n−2)) by 1/(4(N−2)).
2. Instances settled by Corollary G that were open: the unicyclic ones of §0; C₇ + chord (0,3), C₉ + chord (0,3),
   C₉ + chord (0,4), C₅ ⊔ K₂ (all on the certified-gap list of GRAPH_TENSORS, i.e. needing CAT(0) input); C₇ ⊔ K₂;
   in general every graph G with a vertex c of degree 2 such that G − c is bipartite and G is not (e.g. K_{2,3} plus a
   vertex joined to one vertex of each side; C₅ and a 4-cycle glued along an edge; C₉ with an ear of length 2).
3. When no such vertex exists (C₃ ⊔ C₅, two C₅ sharing a vertex, Petersen, C₇², …), L(G) < L_N in every example of the
   family scan, and Theorem G is not sharp.

## 6. Verification

**Search side** (`r43_engine.py`; drivers `r43_caseII_search.py`, `r43_inner_search.py`, `r43_small_search.py`): one
LP over both κ endpoints with a shared mixture θ (candidates from the locally tight families of each case, weights
{0, 1, 2}; with `R43_FREE=1` also free anchor splits), rationalization of θ, exact active-set extraction of the
multipliers at each endpoint (Python `Fraction`), acceptance only after exact slacks ≥ 0 and exact P ≥ 0 at all box
vertices. Every case closed on one box except C₅-IIa y3a (5 leaves), C₃-IIi s++− (4 leaves), C₅⊔K₂ s++−+− (3 leaves),
and A, A2 at κ ≤ 1/6 (2 leaves each). **Reproducibility:** all searches were rerun from scratch in a fresh directory
(`r43_rerun_check.sh` → `r43_rerun_check_output.txt`): 12 of the 13 certificate files are byte-identical, the 13th
(`r43_inner_certs_k1_6.json`) has identical content with a different key order.

**Independent verifier** `r43_verify.py` (sympy + fractions; no code shared with the search or with R39's scripts) →
`r43_verify_output.txt`: **ALL CHECKS PASSED**.
- PART A (local certificates, 90 leaves: R39's 14 and all of R43's). θ ∈ Δ; weights ≥ 0; M₀, M₁ ≥ 0 and ≤ 1/κ₁; the
  localized functional is rebuilt from its definition with κ a symbol (anchor weights 1/κ − M, far-edge count
  1/κ + 1 − n_int − n_coord) and checked to be affine in κ; at both endpoints the identity F = P + Σ μ·slack + Σ c d is
  checked with every slack written in distance symbols, c constant ≥ 0, P free of distances and multilinear; P ≥ 0 at
  every vertex; recomputed minima equal the stored ones (and, for R39, the minima of R39's Table 3.1, e.g. R2b:
  1/2 / 9771252/35874265); the leaves tile the region boxes recomputed from the patterns; ME and coordinate
  multipliers only on actual local edges.
- PART B (coverage, exhaustive): Case I (R39's 14 cases, re-checked) for m = 4..10; Case IIa with reflection for
  m = 4..10 (all 2^{2m} sign vectors land in a left or interior case whose window fits); Case IIi for n = 7, 9, …, 19 (every δ-sign vector has a D1 triple or a
  (bi,bi,mono) window, whose translated η-pattern is one of A, A2, C, C2); the small-cycle region lists are partitions
  of the sign space (first change), resp. cover it up to dihedral symmetry and anchor swap.
- PART C (end to end, exact, 1250 placements): the FULL functional Σθ_iΦ_{λ_i} of an explicit graph (actual N and L_N;
  λ_i ∈ Δ(V) checked), with the multipliers interpolated at κ = 1/(N−2) and every far edge as its own symbol, equals
  P + Σ μ·slack + Σ_far(1 − d_e) + Σ c d exactly, with P ≥ 0 at all vertices. Graphs: C_{2m+1} + pendant at a, at 0,
  at 1, + P₂, + P₃, + two pendants, + pendants at two vertices (m = 4, 5, 7, 11, all 14 R39 cases at extreme window
  positions); Case IIa for m = 4, 5, 6, 9 with pendant, P₂, two pendants, a second tree far away (left cases, also
  reflected; interior cases); Case IIi for m = 3, 4, 5 with depth-2 and depth-3 tails, both frame orientations; all
  small-cycle leaves with four tree configurations; C₅ ⊔ K₂, C₇ ⊔ K₂; and non-unicyclic graphs (C₉ + bridge + C₄,
  C₅ ∪ C₄ glued along an edge with Case I on its 7-cycle, K₄, Petersen).
- PART M (mutations): scaling one multiplier by 1.001, shifting θ, raising one window weight, dropping one multiplier
  (9 leaves × 4, minus one θ-shift on a single-λ leaf) and swapping the anchors of a Case IIa placement — all 35 + 1
  rejected. PART B also checks that the stored patterns and window structures are those used by the coverage rules.

What is assumed: correctness of sympy and Python integers/fractions; the elementary lemmas of §2–§5 (hand proofs above;
Lemma 2.1, the κ-affinity and the window placements are re-checked by PART A/C, the coverage by PART B for the
listed sizes).

## 7. Numerical checks [num] (sanity only)

`r43_endtoend.py` → `r43_endtoend_output.txt`: for 20 unicyclic graphs (C₉/C₁₁/C₁₃/C₇/C₅ + pendant, C₉ + P₂/P₃/two
pendants/pendants at two vertices, C₁₁ + star, C₇ + P₂/P₃/two pendants, C₅ + P₂/P₃/two pendants, C₃ + pendant/P₂/P₃/
two pendants) and 7 non-unicyclic graphs, 100 configurations per space (ℝ², ℝ³, random metric trees, ℝ × tree, H²,
perturbed L-optimal collapsed tripods with perturbation 10⁻⁶–0.3, some with the defect moved to the bisector). The
chain: longest edge → case → normalization → far lemma or coverage rule → window placement → leaf → interpolated
certificate evaluated on the TRUE metric.

Results (`r43_endtoend_output.txt`, 16 200 configurations; `r43_endtoend_general_output.txt`, 2 880 configurations
of the 12 general graphs K_{2,3}+c, θ(2,2,3)+pendant, C₉+ear, C₇|C₅, Petersen, K₄, C₅∪C₄, C₇+chord(0,3),
C₉+chord(0,3)/(0,4), C₅ ⊔ K₂, C₇ ⊔ K₂, 40 per space): **no problem in any configuration.**
- 2 108 + 325 configurations are handled by the far lemma (its bound always holds).
- On the true metrics every interpolated certificate has Φ ≥ 0: min Φ/Σ_E d = 7.8·10⁻⁴ (ℝ²), 1.8·10⁻³ (ℝ³),
  7.7·10⁻⁴ (H²), 6.0·10⁻⁴ (ℝ × tree), 1.2·10⁻⁸ (perturbed tripods), and exactly 0 only in metric trees, at collapsed
  3-cluster configurations where the face certificates vanish identically (any triangle shape). Every hypothesis term
  and Φ − Σμ·slack (= P + Σ_far(1 − d_e) + Σ c d) are ≥ −6·10⁻¹⁶ (rounding at exact zeros).
- 75 of the 77 local cases occur (all 14 R39 cases in Case I, A/A2/C/C2 and L1a–L3b in Case IIa, A/A2 and D5 in Case
  IIi, every small-cycle region); the two that never occur, IIi with C/C2, are not needed (§3.3).
- max Σ_E d / (L_N·C(d)) is 0.999995–0.9999999 at the perturbed tripods of every graph with a tight family (unicyclic or
  general), and at most 0.995 in all other spaces (largest for C₃ + pendant, a paw; 0.903 for C₅ ⊔ K₂). For C₇|C₅ (two
  odd cycles sharing an edge), Petersen and K₄, which have no tight family, it stays ≤ 0.791.

## 8. What is not verified / open

1. **Preprint dependence** (Corollaries U, G only): R1 Thm 2, [E] Thm 4.3 + E-Cor 3.4 + completion; (T) for the lower
   bounds. Theorems U and G are statements about finite semimetrics and do not depend on the preprints.
2. **Computer-assisted steps** are checked by two implementations of my own (search side and `r43_verify.py`); no
   third-party audit yet. R39's 14 certificates, on which Case I (n ≥ 9) and the interior windows rest, were audited
   independently (`audit_r39/`).
3. **Hand proofs** of the window certificates are open, except R39's Lemma 3.2 (case A at κ = 0), Lemma 3.5 (D5 at
   κ = 0) and Lemma 3.6 (triangle, Case I, every κ).
4. **Hypothesis minimality**: Ptolemy only on quadruples containing one longest edge; whether this is necessary is not
   addressed. (For K₃ ⊔ K₂ with the frame on K₂, the search on the closed triangle window at κ = 1/2 did not close the region
   s++− within depth 8 (`r43_small_IIi_m1_disc_output.txt`; search only); R24 settles that graph with 54 boxes.)
5. **Equality cases** are not characterized (numerically only the collapsed tripods).
6. **τ(G) = L(G) for non-bipartite G without a degree-2 vertex c such that G − c is bipartite** is not addressed;
   Theorem G is not sharp there.

## 9. Files

| file | content |
|---|---|
| `r43_engine.py` | framed window certificate LP (general local edge sets), localized functional (2.3), κ-joint LP with shared θ, exact extraction and vertex check (search side) |
| `r43_caseII_search.py` → `r43_caseII_certs_k1_8.json`, `r43_caseII_search_k1_8_output.txt` | Case IIa left windows L1a–L3b, κ ∈ [0, 1/8] |
| `r43_inner_search.py` → `r43_inner_certs_k1_7.json` (+ `_k1_8`, `_k1_6`), `r43_inner_k1_*_output.txt` | D5 (κ ≤ 1/7; 1/8 alternative); D5 and interior A, C, A2, C2 at κ ≤ 1/6 (for C₇ ⊔ K₂) |
| `r43_small_search.py` → `r43_small_{I,IIa,IIi}_m{1,2,3}_certs.json`, `r43_small_IIi_m2_disc_certs.json`, logs `r43_small_*_output.txt` | full-window certificates for the cycle lengths 3, 5, 7, κ-uniform; C₅ ⊔ K₂ |
| `r43_verify.py` → `r43_verify_output.txt` | **independent exact verifier**, PARTS A, B, C, M |
| `r43_rerun_check.sh` → `r43_rerun_check_output.txt` | reproducibility: all searches rerun from scratch, certificates compared |
| `r43_tables.py` → `r43_tables_output.txt` | all cases, mixtures, multiplier counts, exact minima |
| `r43_endtoend.py` → `r43_endtoend_output.txt`, `r43_endtoend_general_output.txt` | end-to-end chain on CAT(0) configurations [num] (unicyclic and general graphs) |

**Reproduction.** (prefix every command with `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
NUMEXPR_NUM_THREADS=1 python3 -I `):
- `r43_caseII_search.py 1/8` (Case IIa left windows); `r43_inner_search.py 1/7 D5`, `r43_inner_search.py 1/6 A C A2 C2 D5`;
- `r43_small_search.py I 3 1/6`, `IIa 3 1/6`, `I 2 1/4`, `IIa 2 1/4`; with `R43_FREE=1`: `IIi 2 1/5`, `I 1 1/2`,
  `IIa 1 1/2`, `IIi 1 1/3`, and (with `R43_TAG=_disc`) `IIi 2 1/4` (C₅ ⊔ K₂) — exactly the list in `r43_rerun_check.sh`;
- `r43_verify.py A B C M` (≈ 5 min with one worker), `r43_tables.py`, `r43_endtoend.py 100`
  (`R43_ONLY_GENERAL=1` or `R43_GRAPHS=...` for the general graphs).


## Audit note (2026-11-29, `audit/AUDIT_R43.md`)

Independent adversarial audit: **NO ERROR FOUND** — no error or gap in Theorem G, Theorem U, the elementary lemmas, the
coverage argument or the κ-ranges; own exact verifier and end-to-end checks of the full functional on many graphs.
Presentation fixes: the title and the summary row "Goal 2" overstate — τ(G) = L_N needs the hypothesis of Corollary U
(an odd cycle with a degree-2 vertex); for the net, τ = 5 < 81/16 = L_6, and even-cycle unicyclic graphs are
bipartite. Theorem U (upper bound) and Corollary U (with the hypothesis) are correct as stated in the body.
