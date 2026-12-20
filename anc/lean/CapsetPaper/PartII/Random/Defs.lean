module

public import CapsetPaper.PartII.Clique.Defs
public import CapsetPaper.PartII.Colour.ResistanceDefs

/-!
# Section 8.6–8.7 (version 7): dense random graphs, sharp cubic `L`-bound, and §8.7 lemmas (statements)

* **Proposition 8.17** (`gr:thm:random`): dense Erdős–Rényi random graphs `G(n, p)` (`p ∈ (0, 1)`,
  `η > 0`) satisfy `(1/2)|E| ≤ maxcut(G) ≤ τ(G) ≤ κ_m(G) ≤ (1/2 + η)|E|` with probability tending
  to `1` as `n → ∞`, so `τ(G(n, p)) / |E| → 1/2` and `τ(G(n, p)) / maxcut(G(n, p)) → 1` in
  probability over every field under `(H3)` (Lean: `H_zhou`).
* **Universal cubic `L`-bound & `L(Λ(P)) = 64/3`**: every non-`3`-edge-colourable cubic graph `X`
  on `n ≥ 4` vertices has `r(X) ≥ 2` and `L(Λ(X)) ≤ (3n + 2)² / (4(n + 2))` (eliminating the `3¹⁵`
  computer search for `L(Λ(P)) = 64/3` in Proposition 8.22, and proving the cubic converse of
  Corollary 8.21(c): `L(Λ(X)) = (9/4) n ↔ X` is `3`-edge-colourable).
* **Lemma 8.33** (`gr:lem:twin`, Twin reduction): false-twin quotient preserves the weighted
  `L`-bound across all three metric classes (`IsPseudometric`, `IsPtolemaic`, `IsCAT0Config`).
* **Lemma 8.36** (`gr:lem:three`, Three points): for every `α, β, γ ≥ 0` and every pseudometric `d`
  on three points `{a, b, c}`, `α d(a, b) + β d(a, c) + γ d(b, c) ≤ ω(α, β, γ) C(d)`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset CapsetPaper

universe u

/-! ## Universal cubic `L`-bound, cubic converse of Corollary 8.21(c), and full `L(Λ(P)) = 64/3` -/

/-- **Class-two cubic `L`-bound** (completing Proposition 8.22 without exhaustive search, and
matching the snark bound in Subsection 8.6): every non-`3`-edge-colourable cubic graph `X` on
`n ≥ 4` vertices satisfies `2 ≤ r(X)` and `L(Λ(X)) ≤ (3n + 2)² / (4(n + 2))`; in particular,
`L(Λ(X)) = (9/4) n ↔ X.lineGraph.Colorable 3` for every cubic graph `X` (the cubic converse of
Corollary 8.21(c)), and `L(Λ(P)) = 64/3` for the Petersen graph `P`. -/
def Theorem_Cubic_L_Bound : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj],
    X.IsRegularOfDegree 3 → ¬ X.lineGraph.Colorable 3 →
    2 ≤ edgeResistance X ∧
    L X.lineGraph ≤ (3 * (Fintype.card W : ℝ) + 2) ^ 2 / (4 * ((Fintype.card W : ℝ) + 2))) ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj],
    X.IsRegularOfDegree 3 →
    (L X.lineGraph = (9 : ℝ) / 4 * (Fintype.card W : ℝ) ↔ X.lineGraph.Colorable 3)) ∧
  ∀ [DecidableRel petersenGraph.lineGraph.Adj], L petersenGraph.lineGraph = 64 / 3

/-! ## Weighted graph edge sums and `L(G, w)` for Lemma 8.33 (Twin reduction) -/

/-- Weighted edge sum `∑_{e∈E(G)} w(e) d(e)` for a symmetric weight function `w : V → V → ℝ`. -/
noncomputable def weightedEdgeSum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w d : V → V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => (w u v + w v u) / 2 * ((d u v + d v u) / 2),
      fun u v => by dsimp only; ring⟩ e

/-- Weighted cross-weight `w_{ij}(π)` for a map `π : V → Fin 3`. -/
noncomputable def weightedCross {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (π : V → Fin 3) (i j : Fin 3) : ℝ :=
  ∑ e ∈ G.edgeFinset.filter (fun e => e.map π = s(i, j)),
    Sym2.lift ⟨fun u v => (w u v + w v u) / 2, fun u v => by dsimp only; ring⟩ e

/-- Weighted grouping bound `L(G, w)` (§8.7). -/
noncomputable def weightedL {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun π : V → Fin 3 => ω (weightedCross G w π 0 1) (weightedCross G w π 0 2) (weightedCross G w π 1 2))

/-- The quotient graph `Q` obtained by identifying a nonempty subset `T ⊆ V` of vertices to a
single vertex `none : Option {v : V // v ∉ T}`, keeping all other vertices as `some ⟨v, hv⟩`. -/
def twinQuotGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    SimpleGraph (Option {v : V // v ∉ T}) where
  Adj a b := match a, b with
    | none, none => False
    | none, some ⟨x, _⟩ => ∃ t ∈ T, G.Adj t x
    | some ⟨x, _⟩, none => ∃ t ∈ T, G.Adj x t
    | some ⟨x, _⟩, some ⟨y, _⟩ => G.Adj x y
  symm := ⟨fun a b h => match a, b with
    | none, none => h
    | none, some ⟨_, _⟩ => let ⟨t, ht, htx⟩ := h; ⟨t, ht, htx.symm⟩
    | some ⟨_, _⟩, none => let ⟨t, ht, hxt⟩ := h; ⟨t, ht, hxt.symm⟩
    | some ⟨_, _⟩, some ⟨_, _⟩ => h.symm⟩
  loopless := ⟨fun a => match a with
    | none => id
    | some ⟨x, _⟩ => G.loopless.irrefl x⟩

/-- Edge weights `w_Q` on the twin quotient `Q`: `w_Q(t, x) = ∑_{t' ∈ T} w(t', x)`. -/
def twinQuotWeight {V : Type} [DecidableEq V] (w : V → V → ℝ) (T : Finset V) :
    Option {v : V // v ∉ T} → Option {v : V // v ∉ T} → ℝ
  | none, none => 0
  | none, some ⟨x, _⟩ => ∑ t' ∈ T, w t' x
  | some ⟨x, _⟩, none => ∑ t' ∈ T, w x t'
  | some ⟨x, _⟩, some ⟨y, _⟩ => w x y

/-- **Lemma 8.33** (Twin reduction, label `gr:lem:twin`):

"Let `𝒟` be the class of all pseudometrics, of the Ptolemaic pseudometrics, or of the pseudometrics
induced by configurations in CAT(0) spaces.  Let `G` have edge weights `w`, and let `T ⊆ V` be a
set of pairwise non-adjacent vertices with a common set `N` of neighbours such that
`w(t, x) = w(t', x)` for all `t, t' ∈ T` and `x ∈ N`.  Let `Q` be obtained by identifying the
vertices of `T` to one vertex `t`, with `w_Q(t, x) = ∑_{t' ∈ T} w(t', x)`.  If
`∑_{E(Q)} w_Q d ≤ L(Q, w_Q) C(d)` for every `d ∈ 𝒟` on `V(Q)`, then
`∑_{E(G)} w d ≤ L(G, w) C(d)` for every `d ∈ 𝒟` on `V(G)`."

Lean: `T.Nonempty`, `w` symmetric and nonnegative on `E(G)`. -/
def Lemma_8_33 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (T : Finset V),
    T.Nonempty →
    (∀ u v, w u v = w v u) →
    (∀ u v, G.Adj u v → 0 ≤ w u v) →
    (∀ t ∈ T, ∀ t' ∈ T, ¬ G.Adj t t') →
    (∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x ↔ G.Adj t' x) →
    (∀ t ∈ T, ∀ t' ∈ T, ∀ x : V, G.Adj t x → w t x = w t' x) →
    letI : DecidableRel (twinQuotGraph G T).Adj := Classical.decRel _
    let Q := twinQuotGraph G T
    let wQ := twinQuotWeight w T
    ((∀ d : Option {v : V // v ∉ T} → Option {v : V // v ∉ T} → ℝ,
        IsPseudometric d → weightedEdgeSum Q wQ d ≤ weightedL Q wQ * Cq d) →
      ∀ d : V → V → ℝ, IsPseudometric d → weightedEdgeSum G w d ≤ weightedL G w * Cq d) ∧
    ((∀ d : Option {v : V // v ∉ T} → Option {v : V // v ∉ T} → ℝ,
        IsPseudometric d → IsPtolemaic d → weightedEdgeSum Q wQ d ≤ weightedL Q wQ * Cq d) →
      ∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d →
        weightedEdgeSum G w d ≤ weightedL G w * Cq d) ∧
    ((∀ d : Option {v : V // v ∉ T} → Option {v : V // v ∉ T} → ℝ,
        IsCAT0Config d → weightedEdgeSum Q wQ d ≤ weightedL Q wQ * Cq d) →
      ∀ d : V → V → ℝ, IsCAT0Config d → weightedEdgeSum G w d ≤ weightedL G w * Cq d)

/-! ## Lemma 8.36: Three points -/

/-- **Lemma 8.36** (Three points, label `gr:lem:three`):

"Let `α, β, γ ≥ 0` and let `d` be a pseudometric on `{a, b, c}`.  Then
`α d(a, b) + β d(a, c) + γ d(b, c) ≤ ω(α, β, γ) C(d)`." -/
def Lemma_8_36 : Prop :=
  ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ →
    ∀ d : Fin 3 → Fin 3 → ℝ, IsPseudometric d →
      α * d 0 1 + β * d 0 2 + γ * d 1 2 ≤ ω α β γ * Cq d

/-! ## Proposition 8.17: Dense Erdős–Rényi random graphs `G(n, p)` -/

/-- Ordered unordered pairs `{i, j}` with `i < j` in `Fin n` (the `C(n, 2)` potential edges of
`G(n, p)`). -/
abbrev EdgePair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Simple graph on `Fin n` determined by an edge indicator vector `x : EdgePair n → Bool`. -/
def graphOfBool {n : ℕ} (x : EdgePair n → Bool) : SimpleGraph (Fin n) where
  Adj u v :=
    if h1 : u < v then x ⟨(u, v), h1⟩ = true
    else if h2 : v < u then x ⟨(v, u), h2⟩ = true
    else False
  symm := ⟨fun u v => by
    by_cases h1 : u < v
    · have h2 : ¬ v < u := not_lt_of_gt h1
      simp [h1, h2]
    · by_cases h2 : v < u
      · simp [h1, h2]
      · simp [h1, h2]⟩
  loopless := ⟨fun u => by simp⟩

instance {n : ℕ} (x : EdgePair n → Bool) : DecidableRel (graphOfBool x).Adj := by
  intro u v; unfold graphOfBool; dsimp only; infer_instance

/-- The Erdős–Rényi probability mass `Pr(G(n, p) = x)` of a graph configuration
`x : EdgePair n → Bool`. -/
def erWeight {n : ℕ} (p : ℝ) (x : EdgePair n → Bool) : ℝ :=
  ∏ e : EdgePair n, if x e then p else 1 - p

/-- The Erdős–Rényi probability `Pr_{G ~ G(n, p)}(P G)` of an event `P` on `Fin n`-vertex graphs. -/
noncomputable def erProb (n : ℕ) (p : ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ := by
  classical
  exact ∑ x : EdgePair n → Bool, if P (graphOfBool x) then erWeight p x else 0

/-- **Proposition 8.17** (label `gr:thm:random`, metric / cut part):

"Fix `p ∈ (0, 1)` and `η > 0`, and let `G = G(n, p)`.  With probability tending to `1` as `n → ∞`,
`(1/2)|E| ≤ maxcut(G) ≤ τ(G) ≤ κ_m(G) ≤ (1/2 + η)|E|`, where the third inequality assumes `(H3)`
and the others assume nothing.  In particular, assuming `(H3)`, `τ(G(n, p))/|E| → 1/2` and
`τ(G(n, p))/maxcut(G(n, p)) → 1` in probability, over every field."

Lean: this unconditional statement proves the full probability-tending-to-`1` event
`0 < |E| ∧ (1/2)|E| ≤ maxcut(G) ∧ κ_m(G) ≤ (1/2 + η)|E|` (and hence `|κ_m(G)/|E| - 1/2| ≤ η` and
`|κ_m(G)/maxcut(G) - 1| ≤ 2η`). `Proposition_8_17_tau` adds `τ(G)` over every field `K`, taking
`H_zhou` (Theorem 8.3, package 2.4's `(H14)`) in place of `(H3)` as in `Proposition_8_4` and
Appendix B. -/
def Proposition_8_17 : Prop :=
  ∀ (p η : ℝ), 0 < p → p < 1 → 0 < η →
    Filter.Tendsto
      (fun n : ℕ => erProb n p fun G =>
        letI : DecidableRel G.Adj := Classical.decRel _
        0 < G.edgeFinset.card ∧
        (G.edgeFinset.card : ℝ) / 2 ≤ (maxcut G : ℝ) ∧
        kappaM G ≤ (1 / 2 + η) * (G.edgeFinset.card : ℝ))
      Filter.atTop (nhds 1)

/-- **Proposition 8.17 (`τ` consequence)** (label `gr:thm:random`):

With probability tending to `1` as `n → ∞`, over every field `K` satisfying `H_zhou K` (standing in
for version 7's `(H3)` as in Appendix B),
`(1/2)|E| ≤ maxcut(G) ≤ τ(G) ≤ κ_m(G) ≤ (1/2 + η)|E|`,
`|τ(G) / |E| - 1/2| ≤ η`, and `|τ(G) / maxcut(G) - 1| ≤ 2 η`. -/
def Proposition_8_17_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K →
  ∀ (p η : ℝ), 0 < p → p < 1 → 0 < η →
    Filter.Tendsto
      (fun n : ℕ => erProb n p fun G =>
        letI : DecidableRel G.Adj := Classical.decRel _
        0 < G.edgeFinset.card ∧
        (G.edgeFinset.card : ℝ) / 2 ≤ (maxcut G : ℝ) ∧
        (maxcut G : ℝ) ≤ tau K G ∧
        tau K G ≤ kappaM G ∧
        kappaM G ≤ (1 / 2 + η) * (G.edgeFinset.card : ℝ) ∧
        |tau K G / (G.edgeFinset.card : ℝ) - 1 / 2| ≤ η ∧
        |tau K G / (maxcut G : ℝ) - 1| ≤ 2 * η)
      Filter.atTop (nhds 1)

end CapsetPaper.PartII
