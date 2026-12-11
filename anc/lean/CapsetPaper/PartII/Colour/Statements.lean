module

public import CapsetPaper.Hyp.PartII
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Version 4 of the paper, §8.6: Theorem 8.23 and Corollary 8.24 (statements)

The statements of Theorem 8.23 (untitled, in the paragraph "Triangle decompositions and
`3`-colourability"; label `gr:thm:colour`) and Corollary 8.24 (label `gr:cor:colour`), added in
version 4 of the paper as the conclusion of Section 8.6.  One `def … : Prop` per part, in the style of
`PartII/Statements.lean`; docstring = printed number and the paper's statement verbatim, followed
by the differences of form.  The proofs are `theorem_8_23_chain`,
`theorem_8_23_equiv` (`Colour/Main.lean`), `theorem_8_23_gap` (`Colour/Gap.lean`) and
`corollary_8_24_kappaP`, `corollary_8_24_tau_lt`, `corollary_8_24_tau_iff` (`Colour/Cor.lean`).

| paper | Lean |
|---|---|
| Theorem 8.23, the chain `L ≤ κ ≤ κ_P ≤ κ_m ≤ 9t/4` | `Theorem_8_23_chain` |
| Theorem 8.23, the equivalence of (i)–(iv) | `Theorem_8_23_equiv` |
| Theorem 8.23, last sentence (the gap `1/(200t²)`) | `Theorem_8_23_gap` |
| Corollary 8.24, first assertion (`κ_P(Λ(X))`) | `Corollary_8_24_kappaP` |
| Corollary 8.24, second assertion (class two: `τ(Λ(X)) < 9n/4`) | `Corollary_8_24_tau_lt` |
| Corollary 8.24, third assertion (`τ(Λ(X)) = 9n/4` iff class one) | `Corollary_8_24_tau_iff` |

Uses the frozen definitions `L`, `kappa`, `kappaP`, `kappaM` (`PartII/Defs.lean`), `tau`
(`Tensor/Graph.lean`) and the named inputs `H_calc`, `H_geod`, `H_cat` (`Hyp/PartI.lean`), `H_rect`,
`H_zhou` (`Hyp/PartII.lean`); the paper's inputs `H:calc`, `H:geod`, `H:cat`, `H:rect`, `H:zhou` are
printed (H1), (H5), (H6), (H13), (H14), and the docstring quotes use the printed labels.  Defines
`IsTriangleDecomposition`.  Not formalized: Proposition 8.25 (label `gr:prop:uniformgap`, the
uniform gap `κ_P(G) ≤ 9t/4 − 10⁻⁶` for non-`3`-colourable `G`; outside the scope of this add-on),
and, by the rules of the development, the remark after the proof of Theorem 8.23 and the
paragraph after Proposition 8.25 (prose claims outside numbered results; its NP-completeness
remark cites [gr:Holyer81]).
-/

@[expose] public section

namespace CapsetPaper.PartII

open CapsetPaper

universe u

/-- `T` is a **partition of the edge set of `G` into triangles** (Theorem 8.23: "a graph whose
edge set is partitioned into `t ≥ 1` triangles", with `t = T.card`): every member of `T` is a set
of three vertices of `G` that are pairwise adjacent (a triangle of `G`), and every edge `uv` of `G`
lies in exactly one member of `T`.

Form note: a triangle is given by its vertex set `Q`; its edge set is `{uv : u ≠ v ∈ Q}`, contained
in `E(G)` by `isClique`.  The edge sets of the members of `T` cover `E(G)` and are pairwise
disjoint exactly when every edge lies in exactly one member (`existsUnique`); distinct members
then share at most one vertex.  (A `structure`, not a `def`, so that the axiom tools do not list
it as a statement.) -/
structure IsTriangleDecomposition {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) :
    Prop where
  /-- every member of `T` has three vertices -/
  card_eq_three : ∀ Q ∈ T, Q.card = 3
  /-- the three vertices of each member are pairwise adjacent -/
  isClique : ∀ Q ∈ T, G.IsClique (Q : Set V)
  /-- every edge lies in exactly one member -/
  existsUnique : ∀ u v, G.Adj u v → ∃! Q, Q ∈ T ∧ u ∈ Q ∧ v ∈ Q

/-- **Theorem 8.23** (untitled; in the paragraph "Triangle decompositions and `3`-colourability";
label `gr:thm:colour`): the chain of inequalities.

"Let `G` be a graph whose edge set is partitioned into `t ≥ 1` triangles.  Then
`L(G) ≤ κ(G) ≤ κ_P(G) ≤ κ_m(G) ≤ 9t/4`, and the following are equivalent: …"

Lean: the triangles are the members of `T` (`IsTriangleDecomposition G T`) and `t = T.card`;
`κ`, `κ_P`, `κ_m` are `kappa`, `kappaP`, `kappaM` (`PartII/Defs.lean`). -/
def Theorem_8_23_chain : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V)), IsTriangleDecomposition G T → 1 ≤ T.card →
      L G ≤ kappa G ∧ kappa G ≤ kappaP G ∧ kappaP G ≤ kappaM G ∧
        kappaM G ≤ 9 / 4 * (T.card : ℝ)

/-- **Theorem 8.23** (untitled; in the paragraph "Triangle decompositions and `3`-colourability";
label `gr:thm:colour`): the equivalences.

"Let `G` be a graph whose edge set is partitioned into `t ≥ 1` triangles.  Then …, and the
following are equivalent:
(i) `G` is `3`-colourable;
(ii) `L(G) = 9t/4`;
(iii) `κ(G) = 9t/4`;
(iv) `κ_P(G) = 9t/4`."

Lean: as in `Theorem_8_23_chain`; "`3`-colourable" is mathlib's `G.Colorable 3` (a proper
colouring `V → Fin 3`); "the following are equivalent" is stated as the three equivalences
(i) ↔ (ii), (i) ↔ (iii), (i) ↔ (iv). -/
def Theorem_8_23_equiv : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V)), IsTriangleDecomposition G T → 1 ≤ T.card →
      (G.Colorable 3 ↔ L G = 9 / 4 * (T.card : ℝ)) ∧
        (G.Colorable 3 ↔ kappa G = 9 / 4 * (T.card : ℝ)) ∧
        (G.Colorable 3 ↔ kappaP G = 9 / 4 * (T.card : ℝ))

/-- **Theorem 8.23** (untitled; in the paragraph "Triangle decompositions and `3`-colourability";
label `gr:thm:colour`): the gap.

"Let `G` be a graph whose edge set is partitioned into `t ≥ 1` triangles.  …  If `G` is not
`3`-colourable, then `κ_P(G) ≤ 9t/4 − 1/(200t²)`."

Lean: as in `Theorem_8_23_chain` and `Theorem_8_23_equiv`. -/
def Theorem_8_23_gap : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V)), IsTriangleDecomposition G T → 1 ≤ T.card →
      ¬ G.Colorable 3 → kappaP G ≤ 9 / 4 * (T.card : ℝ) - 1 / (200 * (T.card : ℝ) ^ 2)

/-- **Corollary 8.24** (label `gr:cor:colour`), first assertion.

"Let `X` be a cubic graph with `n` vertices.  Then `κ_P(Λ(X)) = 9n/4` if `X` is
`3`-edge-colourable, and `κ_P(Λ(X)) ≤ 9n/4 − 1/(200n²)` otherwise."

Lean: `X : SimpleGraph W` on a finite type `W`, cubic = `X.IsRegularOfDegree 3`,
`n = Fintype.card W`; the line graph `Λ(X)` is mathlib's `X.lineGraph`, on the vertex type
`X.edgeSet`, with any decidability instance for its adjacency.  "`X` is `3`-edge-colourable" is
stated as `X.lineGraph.Colorable 3`: a map `E(X) → Fin 3` is a proper edge colouring of `X`
exactly when it is a proper vertex colouring of `Λ(X)` (two edges are adjacent in `Λ(X)` when
they are distinct and share a vertex).  The case `n = 0` (the empty graph, vacuously cubic and
`3`-edge-colourable) is included; there `κ_P(Λ(X)) = 0`. -/
def Corollary_8_24_kappaP : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj], X.IsRegularOfDegree 3 →
      (X.lineGraph.Colorable 3 → kappaP X.lineGraph = 9 / 4 * (Fintype.card W : ℝ)) ∧
        (¬ X.lineGraph.Colorable 3 →
          kappaP X.lineGraph ≤
            9 / 4 * (Fintype.card W : ℝ) - 1 / (200 * (Fintype.card W : ℝ) ^ 2))

/-- **Corollary 8.24** (label `gr:cor:colour`), second assertion.

"Let `X` be a cubic graph with `n` vertices.  …  Consequently, assuming (H1), (H5), (H6) and
(H14), every cubic graph `X` of class two satisfies `τ(Λ(X)) < 9n/4`."

Lean: as in `Corollary_8_24_kappaP`; "of class two" (chromatic index `4`) is "not
`3`-edge-colourable", `¬ X.lineGraph.Colorable 3` (by Vizing's theorem, the chromatic index of a
cubic graph is `3` or `4`).  The inputs are explicit premises over the field at hand: `H_calc`
((H1), `H:calc`), `H_geod` ((H5), `H:geod`), `H_cat` ((H6), `H:cat`), `H_zhou` ((H14),
`H:zhou`). -/
def Corollary_8_24_tau_lt : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_zhou K →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj], X.IsRegularOfDegree 3 → ¬ X.lineGraph.Colorable 3 →
        tau K X.lineGraph < 9 / 4 * (Fintype.card W : ℝ)

/-- **Corollary 8.24** (label `gr:cor:colour`), third assertion.

"Let `X` be a cubic graph with `n` vertices.  …  Consequently, assuming (H1), (H5), (H6) and
(H14), every cubic graph `X` of class two satisfies `τ(Λ(X)) < 9n/4`.  Assuming also (H13),
`τ(Λ(X)) = 9n/4` if and only if `X` is `3`-edge-colourable."

Lean: as in `Corollary_8_24_kappaP`; the premises, explicit and over the field at hand, are
`H_calc` ((H1)), `H_geod` ((H5)), `H_cat` ((H6)), `H_zhou` ((H14)) and `H_rect` ((H13),
`H:rect`); `H_wclg`, the sixth input (H15) of §8, is not assumed.  The case `n = 0` is included
(at `n = 0`, also `τ(Λ(X)) = 0`). -/
def Corollary_8_24_tau_iff : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj], X.IsRegularOfDegree 3 →
        (tau K X.lineGraph = 9 / 4 * (Fintype.card W : ℝ) ↔ X.lineGraph.Colorable 3)

end CapsetPaper.PartII

end
