module

public import CapsetPaper.PartII.Clique.Defs
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Section 8.6 (version 7): negative-type prices, expanders, and `H`-rainbow decompositions (statements)

* **Theorem 8.18** (`gr:thm:negtype`): every pseudometric `d` of negative type satisfies
  `∑_E d ≤ SDP(G) · C(d)`; moreover `SDP(G) ≤ |E|/2 - (n/4) λ_min(G)`, which equals
  `(|E|/2)(1 - λ_min(G) / r)` when `G` is `r`-regular.
* **Remark 8.19** (`gr:cor:negtype`, deterministic claims) together with the immediate corollaries
  after Theorem 8.18: `|E|/2 ≤ maxcut(G) ≤ SDP(G)`, `L(G) ≤ SDP(G)`, unconditional
  `maxcut(G) ≤ τ(G)`, spectral-expander bound `(1/2)|E| ≤ τ(G) ≤ (1/2)(1 + σ/r)|E|` under
  `τ(G) ≤ SDP(G)`, Zhou's triangle-free bound `(2/3)|E| ≤ κ_m(G)`, and strict separation
  `SDP(G) < κ_m(G)` on triangle-free `r`-regular Ramanujan graphs for `r ≥ 35`.
* **Proposition 8.20** (`gr:prop:rainbow`): if `G` has an `H`-rainbow decomposition with `t` parts,
  then `τ(G) = t · τ(H)` over every field `K`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset CapsetPaper

universe u

/-! ## Theorem 8.18: prices of negative type and `SDP(G)` -/

/-- A function `d : V → V → ℝ` is of negative type (Section 8.6):
`∑_{u,v} a_u a_v d(u, v) ≤ 0` for every `a : V → ℝ` with `∑_u a_u = 0`. -/
def IsNegType {V : Type} [Fintype V] (d : V → V → ℝ) : Prop :=
  ∀ a : V → ℝ, (∑ u : V, a u) = 0 → ∑ u : V, ∑ v : V, a u * a v * d u v ≤ 0

/-- The smallest eigenvalue `λ_min(G)` of the real adjacency matrix `A_G` of a finite nonempty
graph `G` (for empty `V`, set to `0`). -/
noncomputable def adjMinEig {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.inf' h (G.isHermitian_adjMatrix ℝ).eigenvalues
  else 0

/-- **Theorem 8.18** (label `gr:thm:negtype`):

"Every pseudometric `d` of negative type on `V` satisfies `∑_E d ≤ SDP(G) C(d)`.  Moreover,
`SDP(G) ≤ |E|/2 - (n/4) λ_min(G)`, where `n = |V|`.  If `G` is `r`-regular, this bound equals
`(|E|/2)(1 - λ_min(G)/r)`."

Lean: `r ≥ 1` in the last identity so division by `r` is genuine (at `r = 0`, `|E| = 0` and
`λ_min = 0`). -/
def Theorem_8_18 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ d : V → V → ℝ, IsPseudometric d → IsNegType d → edgeSum G d ≤ SDP G * Cq d) ∧
    SDP G ≤ (G.edgeFinset.card : ℝ) / 2 - (Fintype.card V : ℝ) / 4 * adjMinEig G ∧
    ∀ r : ℕ, 1 ≤ r → G.IsRegularOfDegree r →
      (G.edgeFinset.card : ℝ) / 2 - (Fintype.card V : ℝ) / 4 * adjMinEig G =
        (G.edgeFinset.card : ℝ) / 2 * (1 - adjMinEig G / (r : ℝ))

/-- **Remark 8.19** (Expanders, label `gr:cor:negtype`, together with the two immediate
corollaries after Theorem 8.18):

* For every graph `G`, `|E|/2 ≤ maxcut(G) ≤ SDP(G)` and `L(G) ≤ SDP(G)`.
* For every field `K`, `maxcut(G) ≤ τ(G)` unconditionally; if `τ(G) ≤ SDP(G)` and `G` is
  `r`-regular (`r ≥ 1`) with every adjacency eigenvalue other than `r` in `[-σ, σ]` (`σ ≥ 0`), then
  `(1/2)|E| ≤ τ(G) ≤ (1/2)(1 + σ/r)|E|`.
* For every triangle-free graph `G`, `κ_m(G) ≥ (2/3)|E|` (Zhou [gr:Zhou26, Remark 5.14]).
* For every `r ≥ 35`, `(1/2)(1 + 2√(r - 1)/r) < 2/3`; in particular, on every nonempty
  triangle-free `r`-regular graph whose non-`r` adjacency eigenvalues lie in
  `[-2√(r - 1), 2√(r - 1)]`, `SDP(G) < κ_m(G)` (so Theorem 8.18 fails for general pseudometrics).

Lean: this packages the deterministic spectral, cut, tripod and triangle-free metric claims of
Remark 8.19 and the paragraph following Theorem 8.18; the probabilistic/literature statements
(`α_GW` rounding, `G(n, p)`, existence of LPS/random Ramanujan graphs) and the sufficient-condition
items (i)–(iv) for `τ(G) ≤ SDP(G)` are not formalized. -/
def Remark_8_19 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.edgeFinset.card : ℝ) / 2 ≤ maxcut G ∧ maxcut G ≤ SDP G ∧ L G ≤ SDP G) ∧
  (∀ (K : Type u) [Field K]
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    maxcut G ≤ tau K G ∧
    ∀ (r : ℕ) (σ : ℝ), 1 ≤ r → 0 ≤ σ → G.IsRegularOfDegree r →
      (∀ k : V, (G.isHermitian_adjMatrix ℝ).eigenvalues k = (r : ℝ) ∨
        |(G.isHermitian_adjMatrix ℝ).eigenvalues k| ≤ σ) →
      tau K G ≤ SDP G →
      (1 / 2 : ℝ) * (G.edgeFinset.card : ℝ) ≤ tau K G ∧
        tau K G ≤ (1 / 2 : ℝ) * (1 + σ / (r : ℝ)) * (G.edgeFinset.card : ℝ)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → (2 / 3 : ℝ) * (G.edgeFinset.card : ℝ) ≤ kappaM G) ∧
  (∀ r : ℕ, 35 ≤ r →
    (1 / 2 : ℝ) * (1 + 2 * Real.sqrt ((r : ℝ) - 1) / (r : ℝ)) < 2 / 3) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
    35 ≤ r → G.IsRegularOfDegree r → G.CliqueFree 3 →
    (∀ k : V, (G.isHermitian_adjMatrix ℝ).eigenvalues k = (r : ℝ) ∨
      |(G.isHermitian_adjMatrix ℝ).eigenvalues k| ≤ 2 * Real.sqrt ((r : ℝ) - 1)) →
    SDP G < kappaM G ∧ ∃ d : V → V → ℝ, IsPseudometric d ∧ SDP G * Cq d < edgeSum G d)

/-! ## Proposition 8.20: `H`-rainbow decompositions -/

/-- An `H`-rainbow decomposition of `G` with parts indexed by `ι` (text before
Proposition 8.20): injective graph homomorphisms `emb i : H →g G` (giving subgraphs `H_i ≅ H` of
`G`) whose edge sets partition `E(G)`, together with a homomorphism `φ : G →g H` whose restriction
to each `H_i` is an isomorphism onto `H`. -/
structure IsHRainbowDecomp {V W ι : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (emb : ι → (H →g G)) (φ : G →g H) : Prop where
  emb_inj : ∀ i : ι, Function.Injective (emb i)
  edge_partition : ∀ u v : V, G.Adj u v →
    ∃! p : ι × Sym2 W, p.2 ∈ H.edgeSet ∧ p.2.map (emb p.1) = s(u, v)
  phi_iso : ∀ i : ι, ∃ α : H ≃g H, ∀ x : W, φ (emb i x) = α x

/-- **Proposition 8.20** (label `gr:prop:rainbow`):

"If `G` has an `H`-rainbow decomposition with `t` parts, then `τ(G) = t τ(H)` over every field."

Lean: `t = Fintype.card ι`; holds unconditionally over every field `K` (including `t = 0` or
edgeless `H`). -/
def Proposition_8_20 : Prop :=
  ∀ (K : Type u) [Field K]
    (V W ι : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (emb : ι → (H →g G)) (φ : G →g H),
    IsHRainbowDecomp G H emb φ → tau K G = (Fintype.card ι : ℝ) * tau K H

end CapsetPaper.PartII
