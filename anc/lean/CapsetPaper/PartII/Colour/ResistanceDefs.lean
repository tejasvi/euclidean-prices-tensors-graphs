module

public import CapsetPaper.PartII.Colour.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Section 8.6 (version 7): uniform gap and resistance (definitions and statements)

Proposition 8.25 (`gr:prop:uniformgap`), Lemma 8.26 (`gr:lem:twotriangles`), Proposition 8.27
(`gr:prop:resistance`), the subcubic resistance identity (`[FMS18, Theorem 7(iii)]`), and
Corollary 8.28 (`gr:cor:resistance`) of "Euclidean prices for tensors and graphs" (version 7).

| paper | Lean |
|---|---|
| Proposition 8.25 (`κ_P` gap `10⁻⁶`, general and cubic `Λ(X)`) | `Proposition_8_25` |
| Proposition 8.25 (`τ(Λ(X)) ≤ 9n/4 − 10⁻⁶`, `H_zhou` for `(H3)`) | `Proposition_8_25_tau` |
| Lemma 8.26 (two triangles with `δ_Q < 10⁻⁶`, unique nearest point bijection) | `Lemma_8_26` |
| Proposition 8.27 (`10⁻⁶ β(G) ≤ 9t/4 − κ_P(G) ≤ 9t/4 − L(G) ≤ 9/4 β(G)`) | `Proposition_8_27` |
| Subcubic vertex resistance = edge resistance (`[FMS18, Theorem 7(iii)]`) | `Fact_subcubic_resistance` |
| Corollary 8.28 (cubic `X`, bounds for `κ_P(Λ(X))` and `L(Λ(X))`) | `Corollary_8_28` |
| Corollary 8.28 (cubic `X`, bounds for `τ(Λ(X))`, `H_zhou` for `(H3)`) | `Corollary_8_28_tau` |

Uses `IsTriangleDecomposition` (`PartII/Colour/Statements.lean`), `sQ` (`PartII/Colour/Basic.lean`),
`L`, `kappaP`, `Cq`, `IsPseudometric`, `IsPtolemaic` (`PartII/Defs.lean`), `tau` (`Tensor/Graph.lean`),
and `H_calc`, `H_geod`, `H_cat`, `H_rect`, `H_zhou`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset CapsetPaper CapsetPaper.PartII.Colour

universe u

/-- A set `Q` of vertices is **rainbow** under `π : V → Fin 3` when distinct members of `Q` receive
distinct colours. -/
def IsRainbow {V : Type} (π : V → Fin 3) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → π u ≠ π v

instance {V : Type} [DecidableEq V] (π : V → Fin 3) (Q : Finset V) : Decidable (IsRainbow π Q) := by
  unfold IsRainbow
  infer_instance

/-- The number of triangles of `T` that are not rainbow under `π : V → Fin 3`. -/
def nonRainbowCount {V : Type} [DecidableEq V] (T : Finset (Finset V)) (π : V → Fin 3) : ℕ :=
  (T.filter (fun Q => ¬ IsRainbow π Q)).card

/-- **`β(G)`** (Proposition 8.27, with respect to a triangle partition `T`): "the least number of
triangles of the partition that are not rainbow under a map `V(G) → {1, 2, 3}`". -/
def betaTri {V : Type} [Fintype V] [DecidableEq V] (T : Finset (Finset V)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun π : V → Fin 3 => nonRainbowCount T π)

/-- **Vertex resistance** of a graph `X`: "the least number of vertices whose deletion leaves a
`3`-edge-colourable graph". -/
noncomputable def vertexResistance {W : Type} (X : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset W, S.card = k ∧ (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3}

/-- **Edge resistance** `r(X)` of a graph `X` (Steffen 1998; text before Corollary 8.28): "the
least number of edges whose deletion leaves a `3`-edge-colourable graph". -/
noncomputable def edgeResistance {W : Type} (X : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Sym2 W), F.card = k ∧
    (X.deleteEdges (F : Set (Sym2 W))).lineGraph.Colorable 3}

/-- **Lemma 8.26** (label `gr:lem:twotriangles`):

"Let `G` be a graph whose edge set is partitioned into triangles, let `d` be a Ptolemaic
pseudometric on `V(G)` with `C(d) = 1`, and define `δ_Q` as in the proof of Theorem 8.23.  If `Q_0`
and `Q_1` are triangles of the partition with `δ_{Q_0}, δ_{Q_1} < 10⁻⁶`, then every `y ∈ Q_1` has a
unique nearest point `σ(y)` in `Q_0`, and `σ : Q_1 → Q_0` is a bijection."

Lean: `δ_Q = 9/4 - sQ d Q`; `σ : Q_1 → Q_0` is a map between subtypes `↥Q_1 → ↥Q_0` that is
bijective and satisfies `d y (σ y) < d y z` for every `z ∈ Q_0` with `z ≠ σ y` (strictly unique
nearest point). -/
def Lemma_8_26 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V)), IsTriangleDecomposition G T →
    ∀ (d : V → V → ℝ), IsPseudometric d → IsPtolemaic d → Cq d = 1 →
    ∀ Q₀ ∈ T, ∀ Q₁ ∈ T, 9 / 4 - sQ d Q₀ < 1 / 10 ^ 6 → 9 / 4 - sQ d Q₁ < 1 / 10 ^ 6 →
      ∃ σ : ↥Q₁ → ↥Q₀, Function.Bijective σ ∧
        ∀ y : ↥Q₁, ∀ z : ↥Q₀, z ≠ σ y → d y.1 (σ y).1 < d y.1 z.1

/-- **Proposition 8.25** (label `gr:prop:uniformgap`), the `κ_P` assertions:

"Let `G` be a graph whose edge set is partitioned into `t ≥ 1` triangles.  If `G` is not
`3`-colourable, then `κ_P(G) ≤ 9t/4 − 10⁻⁶`.  In particular, for every cubic graph `X` of class two
with `n` vertices, `κ_P(Λ(X)) ≤ 9n/4 − 10⁻⁶`, …"

Lean: `G` not `3`-colourable is `¬ G.Colorable 3`; cubic `X` of class two is
`X.IsRegularOfDegree 3` and `¬ X.lineGraph.Colorable 3`, as in `Corollary_8_24_kappaP`. -/
def Proposition_8_25 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (T : Finset (Finset V)), IsTriangleDecomposition G T → 1 ≤ T.card →
        ¬ G.Colorable 3 → kappaP G ≤ 9 / 4 * (T.card : ℝ) - 1 / 10 ^ 6) ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj], X.IsRegularOfDegree 3 → ¬ X.lineGraph.Colorable 3 →
        kappaP X.lineGraph ≤ 9 / 4 * (Fintype.card W : ℝ) - 1 / 10 ^ 6)

/-- **Proposition 8.25** (label `gr:prop:uniformgap`), the `τ` assertion:

"… and `τ(Λ(X)) ≤ 9n/4 − 10⁻⁶` assuming (H1), (H3), (H5) and (H6)."

Lean: explicit premises over the field `K`, taking `H_zhou` (Theorem 8.3, package 2.4's `(H14)`) in
place of `(H3)` (`H_field`), as in `Proposition_8_4`, `Corollary_8_24_tau_lt` and Appendix B. -/
def Proposition_8_25_tau : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_zhou K →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj], X.IsRegularOfDegree 3 → ¬ X.lineGraph.Colorable 3 →
        tau K X.lineGraph ≤ 9 / 4 * (Fintype.card W : ℝ) - 1 / 10 ^ 6

/-- **Proposition 8.27** (label `gr:prop:resistance`):

"Let `G` be a graph whose edge set is partitioned into `t ≥ 1` triangles, and let `β(G)` be the
least number of triangles of the partition that are not rainbow under a map `V(G) → {1, 2, 3}` (it
depends on the partition).  Then
`10⁻⁶ β(G) ≤ 9t/4 − κ_P(G) ≤ 9t/4 − L(G) ≤ 9/4 β(G)`."

Lean: `β(G)` is `betaTri T`. -/
def Proposition_8_27 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V)), IsTriangleDecomposition G T → 1 ≤ T.card →
      1 / 10 ^ 6 * (betaTri T : ℝ) ≤ 9 / 4 * (T.card : ℝ) - kappaP G ∧
      9 / 4 * (T.card : ℝ) - kappaP G ≤ 9 / 4 * (T.card : ℝ) - L G ∧
      9 / 4 * (T.card : ℝ) - L G ≤ 9 / 4 * (betaTri T : ℝ)

/-- **Subcubic resistance** (in-text fact before Corollary 8.28, `[FMS18, Theorem 7(iii)]`):
"For subcubic graphs the vertex resistance equals the resistance `r(X)`, the least number of edges
whose deletion leaves a `3`-edge-colourable graph". -/
def Fact_subcubic_resistance : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj],
    (∀ v : W, X.degree v ≤ 3) → vertexResistance X = edgeResistance X

/-- **Corollary 8.28** (label `gr:cor:resistance`), first assertion:

"Let `X` be a cubic graph with `n` vertices and resistance `r(X)`.  Then
`10⁻⁶ r(X) ≤ 9n/4 − κ_P(Λ(X)) ≤ 9n/4 − L(Λ(X)) ≤ 9/4 r(X)`."

Lean: `r(X)` is `edgeResistance X`; includes `n = 0` (where all quantities are `0`). -/
def Corollary_8_28 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj], X.IsRegularOfDegree 3 →
      1 / 10 ^ 6 * (edgeResistance X : ℝ) ≤ 9 / 4 * (Fintype.card W : ℝ) - kappaP X.lineGraph ∧
      9 / 4 * (Fintype.card W : ℝ) - kappaP X.lineGraph ≤
        9 / 4 * (Fintype.card W : ℝ) - L X.lineGraph ∧
      9 / 4 * (Fintype.card W : ℝ) - L X.lineGraph ≤ 9 / 4 * (edgeResistance X : ℝ)

/-- **Corollary 8.28** (label `gr:cor:resistance`), second assertion:

"Consequently, assuming (H1), (H3), (H5), (H6) and (H13), the same bounds hold for
`9n/4 − τ(Λ(X))`."

Lean: explicit premises over `K`, taking `H_zhou` (Theorem 8.3, package 2.4's `(H14)`) in place of
`(H3)` (`H_field`), as in `Corollary_8_24_tau_iff` and Appendix B; includes `n = 0`. -/
def Corollary_8_28_tau : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj], X.IsRegularOfDegree 3 →
        1 / 10 ^ 6 * (edgeResistance X : ℝ) ≤ 9 / 4 * (Fintype.card W : ℝ) - tau K X.lineGraph ∧
        9 / 4 * (Fintype.card W : ℝ) - tau K X.lineGraph ≤ 9 / 4 * (edgeResistance X : ℝ)

end CapsetPaper.PartII
