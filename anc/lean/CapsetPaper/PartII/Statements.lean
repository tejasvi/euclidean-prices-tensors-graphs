module

public import CapsetPaper.Hyp.PartII

/-!
# Part II (§8, §10.2): statements

One `def … : Prop` per numbered result; docstring = printed number and the paper's statement
verbatim.  The printed numbers are those of version 2 of the paper, which inserts Proposition 8.10
(Proposition L, `Proposition_L` in `PartII/PropLStatement.lean`) and renumbers the old 8.10–8.14 as
8.11–8.15.  The Lean identifiers keep the version 1 numbers: for example, `Theorem_8_11_i` is
Theorem 8.12 (i).  Hypotheses listed in an "Assume …" are explicit premises, taken over the field
at hand ("over every field": `∀ K, H… K → … → conclusion over K`).  Proofs come later as
`theorem … : <Name>`.

| paper | Lean |
|---|---|
| Theorem C (`thm:D`) | `TheoremC` |
| Proposition 8.2 | `Proposition_8_2` |
| Theorem 8.3 | `Theorem_8_3` (= `∀ K, H_zhou K`, i.e. (H14); assumed, not proved) |
| Proposition 8.4 | `Proposition_8_4` |
| Lemma 8.5 | `Lemma_8_5` |
| Theorem 8.6 (i), (ii) | `Theorem_8_6_i`, `Theorem_8_6_ii` |
| Corollary 8.7 | `Corollary_8_7` |
| Lemma 8.9 | `Lemma_8_9` |
| Proposition 8.10 (Proposition L) | `Proposition_L` (`PartII/PropLStatement.lean`) |
| Proposition 8.11 (a), (b) | `Proposition_8_10_a`, `Proposition_8_10_b` |
| Theorem 8.12 (i)–(iii) | `Theorem_8_11_i`, `Theorem_8_11_ii`, `Theorem_8_11_iii` |
| Lemma 8.14 | `Lemma_8_13` |
| Theorem 8.15 | `Theorem_8_14` |
| Proposition 10.4 | `Proposition_10_4` |

Definitions 8.1 and 8.13 are in `PartII/Defs.lean`.  Not formalized (by the rules of the
development): Remark 8.8, Observation 10.1, Question 10.2, Conjecture 10.3 (its evidence is
`Conj_10_3_evidence`, `PartII/Conj103.lean`), Remark 10.5, Conjecture 10.6, and prose claims
outside numbered results.
-/

@[expose] public section

namespace CapsetPaper.PartII

open CapsetPaper

universe u v

/-- **Theorem C** (`thm:D`, printed "C", partly computer-assisted).

"Assume (H1), (H5), (H6) and (H13)–(H15).  Over every field, `τ(G) = L(G)` for every graph with at
most six vertices, and `τ(C̄₇) = 81/8`, `τ(C̄₉) = 363/20`, `τ(C̄₁₁) = 169/6`, `τ(C̄₁₃) = 1125/28`,
`τ(C̄₁₅) = 867/16`."  (Paper II v2: `C̄₁₃` and `C̄₁₅` added.) -/
def TheoremC : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K → H_wclg K →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V ≤ 6 → tau K G = L G) ∧
      tau K (cycleCompl 7) = 81 / 8 ∧ tau K (cycleCompl 9) = 363 / 20 ∧
      tau K (cycleCompl 11) = 169 / 6 ∧ tau K (cycleCompl 13) = 1125 / 28 ∧
      tau K (cycleCompl 15) = 867 / 16

/-- **Proposition 8.2** (Lower bound).

"Assume (H13).  Then `τ(G) ≥ L(G)` for every graph `G`.  If `L(G) = maxcut(G)`, no assumption is
needed." -/
def Proposition_8_2 : Prop :=
  (∀ (K : Type u) [Field K], H_rect K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      L G ≤ tau K G) ∧
  (∀ (K : Type u) [Field K],
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      L G = maxcut G → L G ≤ tau K G)

/-- **Theorem 8.3** (Zhou [gr:Zhou26, Lemma 5.1]).

"For every spectral point `F` on a finite set `V` over any field, `C(d_F) ≤ 1 = δ_F(V)`."

This is the external result (H14), `H_zhou`, over every field; it is assumed where the paper
assumes (H14) and is not proved. -/
def Theorem_8_3 : Prop := ∀ (K : Type u) [Field K], H_zhou K

/-- **Proposition 8.4** (Upper bound).

"Assume (H1), (H5), (H6) and (H14).  Then `τ(G) ≤ κ(G)` for every graph `G`.  Assuming (H14)
alone, `τ(G) ≤ κ_m(G)`." -/
def Proposition_8_4 : Prop :=
  (∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      tau K G ≤ kappa G) ∧
  (∀ (K : Type u) [Field K], H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      tau K G ≤ kappaM G)

/-- **Lemma 8.5** (Tripod configurations).

"Let `G` have at least one edge, and let `π` attain `L(G)`.  Some configuration of `V` in a metric
tree, which maps each class of `π` to one point, satisfies `∑_{e∈E} d(e) = L(G) C(d) > 0`."

Lean: "metric tree" is `Geom.IsRTree`; `d` is the pseudometric induced by the
configuration `x`. -/
def Lemma_8_5 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.Nonempty → ∀ π : V → Fin 3,
      ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2) = L G →
      ∃ (Y : Type) (_ : MetricSpace Y), Geom.IsRTree Y ∧ ∃ x : V → Y,
        (∀ u v, π u = π v → x u = x v) ∧
        edgeSum G (fun u v => dist (x u) (x v)) = L G * Cq (fun u v => dist (x u) (x v)) ∧
        0 < L G * Cq (fun u v => dist (x u) (x v))

/-- **Theorem 8.6 (i)** (computer-assisted).

"Let `G` be a connected graph with at most six vertices.  (i) Every configuration of `V(G)` in a
CAT(0) space satisfies `∑_{e∈E} d(e) ≤ L(G) C(d)`.  For every graph not in Table 5 this holds for
all pseudometrics `d` on `V(G)`, and for the graphs of Table 5 other than `K₁ ∨ (K₃ ⊔ K₂)` it holds
for all Ptolemaic pseudometrics.  …  Part (i) is computer-assisted: the identities for the 104
non-bipartite graphs on four to six vertices outside Table 5 are checked by machine, and the ten
graphs of Table 5 have box certificates."

Lean: "in Table 5" is `InTable5` (isomorphic to one of the ten listed graphs, vertex labels of
`graphs/census6/`); CAT(0) spaces range over every universe (`Type v`). -/
def Theorem_8_6_i : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → Fintype.card V ≤ 6 →
      (∀ (Y : Type v) [MetricSpace Y], Geom.IsCAT0 Y → ∀ x : V → Y,
        edgeSum G (fun u v => dist (x u) (x v)) ≤ L G * Cq (fun u v => dist (x u) (x v))) ∧
      (¬ InTable5 G → ∀ d : V → V → ℝ, IsPseudometric d → edgeSum G d ≤ L G * Cq d) ∧
      (InTable5 G → IsEmpty (G ≃g tabK1K3K2) →
        ∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d → edgeSum G d ≤ L G * Cq d)

/-- **Theorem 8.6 (ii)**.

"Let `G` be a connected graph with at most six vertices.  …  (ii) Assume (H1), (H5), (H6), (H13)
and (H14).  Then `τ(G) = L(G)` over every field." -/
def Theorem_8_6_ii : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → Fintype.card V ≤ 6 → tau K G = L G

/-- **Corollary 8.7**.

"Assume (H1), (H5), (H6), (H13) and (H14), and for the three graphs `K₃ ⊔ K₂`, `K₃ ⊔ P₃` and
`paw ⊔ K₂` also (H15).  Then `τ(G) = L(G)` for every graph `G` with at most six vertices,
connected or not."

Lean: (H15) is required exactly when `G` is one of the three graphs up to isolated vertices
(`IsWCLGCase`, as in the proof: "An isolated vertex changes neither `τ` … nor `L`"). -/
def Corollary_8_7 : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V ≤ 6 → (IsWCLGCase G → H_wclg K) → tau K G = L G

/-- The map `π` of Lemma 8.9 on `ℤ/(2m+1)`: classes `A = {0, …, m−1}` (`0`), `B = {m, …, 2m−1}`
(`1`) and `{2m}` (`2`). -/
def lemma89Partition (m : ℕ) : Fin (2 * m + 1) → Fin 3 := fun v =>
  if v.val < m then 0 else if v.val < 2 * m then 1 else 2

/-- **Lemma 8.9**.

"For `m ≥ 2`, the map `π` with classes `A = {0,…,m−1}`, `B = {m,…,2m−1}` and `{2m}` has weights
`(m²−1, m−1, m−1)` on `C̄_{2m+1}`.  Hence `L(C̄_{2m+1}) ≥ (m−1) ω(m+1,1,1) = L_m`." -/
def Lemma_8_9 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (crossWeight (cycleCompl (2 * m + 1)) (lemma89Partition m) 0 1 = m ^ 2 - 1 ∧
      crossWeight (cycleCompl (2 * m + 1)) (lemma89Partition m) 0 2 = m - 1 ∧
      crossWeight (cycleCompl (2 * m + 1)) (lemma89Partition m) 1 2 = m - 1) ∧
    ((m : ℝ) - 1) * ω ((m : ℝ) + 1) 1 1 ≤ L (cycleCompl (2 * m + 1)) ∧
    ((m : ℝ) - 1) * ω ((m : ℝ) + 1) 1 1 = Lm m

/-- **Proposition 8.11 (a)** (8.10 (a) in version 1, as in the identifier).

"For `m ≥ 2`, every pseudometric `d` on `ℤ/2m` satisfies `∑_{E(C̄_{2m})} d ≤ (m²−2) C(d)`.
Consequently `τ(C̄_{2m}) = L(C̄_{2m}) = maxcut(C̄_{2m}) = m²−2`, where the upper bound assumes
(H14) and the lower bound assumes nothing."

Lean: the inequality; `L = maxcut = m² − 2`; the unconditional lower bound `m² − 2 ≤ τ`; and the
upper bound `τ ≤ m² − 2` under (H14), over every field. -/
def Proposition_8_10_a : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ d : Fin (2 * m) → Fin (2 * m) → ℝ, IsPseudometric d →
    edgeSum (cycleCompl (2 * m)) d ≤ ((m : ℝ) ^ 2 - 2) * Cq d) ∧
  (∀ m : ℕ, 2 ≤ m →
    L (cycleCompl (2 * m)) = (m : ℝ) ^ 2 - 2 ∧
      (maxcut (cycleCompl (2 * m)) : ℝ) = (m : ℝ) ^ 2 - 2) ∧
  (∀ (K : Type u) [Field K], ∀ m : ℕ, 2 ≤ m → (m : ℝ) ^ 2 - 2 ≤ tau K (cycleCompl (2 * m))) ∧
  (∀ (K : Type u) [Field K], H_zhou K →
    ∀ m : ℕ, 2 ≤ m → tau K (cycleCompl (2 * m)) ≤ (m : ℝ) ^ 2 - 2)

/-- **Proposition 8.11 (b)** (8.10 (b) in version 1, as in the identifier).

"For `m ≥ 2`, `κ_m(C̄_{2m+1}) = (2m+1)²(m−1)(m+2)/(4m(m+1)) = L_m + (m−1)/(2m(m+1))`." -/
def Proposition_8_10_b : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    kappaM (cycleCompl (2 * m + 1)) =
        (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) + 2) / (4 * m * ((m : ℝ) + 1)) ∧
      (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) + 2) / (4 * m * ((m : ℝ) + 1)) =
        Lm m + ((m : ℝ) - 1) / (2 * m * ((m : ℝ) + 1))

/-- **Theorem 8.12 (i)** (computer-assisted; 8.11 (i) in version 1, as in the identifier).

"Let `m ∈ {3,4,5,6,7}`.  (i) Every Ptolemaic pseudometric `d` on `ℤ/(2m+1)` satisfies
`∑_{E(C̄_{2m+1})} d ≤ L_m C(d)`.  …  Part (i) is computer-assisted."  (Paper II v2: `m = 6` and
`m = 7` added.) -/
def Theorem_8_11_i : Prop :=
  ∀ m : ℕ, m ∈ ({3, 4, 5, 6, 7} : Finset ℕ) → ∀ d : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ,
    IsPseudometric d → IsPtolemaic d → edgeSum (cycleCompl (2 * m + 1)) d ≤ Lm m * Cq d

/-- **Theorem 8.12 (ii)** (8.11 (ii) in version 1, as in the identifier).

"Let `m ∈ {3,4,5,6,7}`.  …  (ii) `L(C̄_{2m+1}) = L_m`."  (Paper II v2: `m = 6` and `m = 7`
added.) -/
def Theorem_8_11_ii : Prop :=
  ∀ m : ℕ, m ∈ ({3, 4, 5, 6, 7} : Finset ℕ) → L (cycleCompl (2 * m + 1)) = Lm m

/-- **Theorem 8.12 (iii)** (8.11 (iii) in version 1, as in the identifier).

"Let `m ∈ {3,4,5,6,7}`.  …  (iii) Assume (H1), (H5), (H6), (H13) and (H14).  Then, over every
field, `τ(C̄₇) = 81/8`, `τ(C̄₉) = 363/20`, `τ(C̄₁₁) = 169/6`, `τ(C̄₁₃) = 1125/28`,
`τ(C̄₁₅) = 867/16`."  (Paper II v2: `C̄₁₃` and `C̄₁₅` added.) -/
def Theorem_8_11_iii : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    tau K (cycleCompl 7) = 81 / 8 ∧ tau K (cycleCompl 9) = 363 / 20 ∧
      tau K (cycleCompl 11) = 169 / 6 ∧ tau K (cycleCompl 13) = 1125 / 28 ∧
      tau K (cycleCompl 15) = 867 / 16

/-- **Lemma 8.14** (Difference form of Ptolemy's inequality; 8.13 in version 1, as in the
identifier).

"Let `a, b, c, e` be points of a Ptolemaic pseudometric space with `d(a,c) ∈ [μ−r, μ+r]`,
`d(b,c) ∈ [μ'−r', μ'+r']` and `d(a,b) ≤ h`.  Then
`μ (d(b,e) − d(b,c)) − μ' (d(a,e) − d(a,c)) ≤ (h + r + r') d(c,e)`." -/
def Lemma_8_13 : Prop :=
  ∀ (X : Type v) (d : X → X → ℝ), IsPseudometric d → IsPtolemaic d →
    ∀ (a b c e : X) (μ r μ' r' h : ℝ),
      d a c ∈ Set.Icc (μ - r) (μ + r) → d b c ∈ Set.Icc (μ' - r') (μ' + r') → d a b ≤ h →
        μ * (d b e - d b c) - μ' * (d a e - d a c) ≤ (h + r + r') * d c e

/-- **Theorem 8.15** (8.14 in version 1, as in the identifier).

"Let `G = K₁ ∨ (K₄ ⊔ K₂)`, with the complete graph on `a₁,…,a₄`, the edge `b₁b₂`, and a vertex `c`
joined to all others.  Then `L(G) = 169/20` and `κ(G) ≥ 70676542/8356035 = 8.4581…`.
Explicitly, let `T₄` and `T₃` be metric stars with four and three legs of length `10³`, and let
`X = T₄ × T₃` with the `ℓ₂` product metric.  Place `a_i` at the point at distance `360` from the
center on leg `i` of `T₄`, times the center of `T₃`.  Place `b_j` at the center of `T₄` times the
point at distance `325` on leg `j` of `T₃`, and `c` at the center of `T₄` times the point at
distance `627` on leg `3` of `T₃`.  Then `∑_{e∈E} d(e) = 9766`, `C(d) = 8356035/7237`,
`∑_E d / C(d) = 70676542/8356035 > 169/20`.  The value of `L(G)` and the concavity step below
are checked by computer."

Lean: `graphK1K4K2` (`a_i = i − 1`, `b_j = j + 3`, `c = 6`), the configuration `configK1K4K2` in
`XStar = WithLp 2 (metricStar 4 1000 × metricStar 3 1000)`.  The decimal `8.4581…` is omitted. -/
def Theorem_8_14 : Prop :=
  let d : Fin 7 → Fin 7 → ℝ := fun u v => dist (configK1K4K2 u) (configK1K4K2 v)
  L graphK1K4K2 = 169 / 20 ∧ (70676542 / 8356035 : ℝ) ≤ kappa graphK1K4K2 ∧
    edgeSum graphK1K4K2 d = 9766 ∧ Cq d = 8356035 / 7237 ∧
    edgeSum graphK1K4K2 d / Cq d = 70676542 / 8356035 ∧ (169 / 20 : ℝ) < 70676542 / 8356035

/-- **Proposition 10.4**.

"Let `m ≥ 2`, and suppose that every convex `(2m+1)`-gon `(p₀,…,p_{2m})` in the plane, degenerate
ones included, has a vertex `k` with `F_k ≥ 0` for its pseudometric `|p_u p_v|`.  Then every
configuration of `ℤ/(2m+1)` in a CAT(0) space satisfies `E_d ≤ L_m C(d)`."

Lean: convex polygons are `IsConvexPolygon` (edge directions turning monotonically through at most
one full turn; see its docstring), `|p_u p_v|` is `eucl`, `E_d` is the edge sum over `C̄_{2m+1}`. -/
def Proposition_10_4 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ p : Fin (2 * m + 1) → ℝ × ℝ, IsConvexPolygon p →
      ∃ k, 0 ≤ Fk m (fun u v => eucl (p u) (p v)) k) →
    ∀ (Y : Type v) [MetricSpace Y], Geom.IsCAT0 Y → ∀ x : Fin (2 * m + 1) → Y,
      edgeSum (cycleCompl (2 * m + 1)) (fun u v => dist (x u) (x v)) ≤
        Lm m * Cq (fun u v => dist (x u) (x v))

end CapsetPaper.PartII

end
