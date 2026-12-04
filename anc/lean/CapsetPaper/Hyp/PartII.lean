module

public import CapsetPaper.Hyp.PartI
public import CapsetPaper.PartII.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# The external results (H13)–(H15) of the paper's §8.1

"*Dependence.*  Besides the inputs (H1), (H5) and (H6) of Section 2.3, the results of this section
use exactly the following three external results." (§8.1)

Each hypothesis is a `Prop` parametrized by the field `K`.  Docstrings quote the paper verbatim,
cite the source, and record differences of form.
-/

@[expose] public section

namespace CapsetPaper

open Tensor PartII

universe u

variable (K : Type u) [Field K]

/-- The full statement of the Lean theorem cited in (H13): over the field `K`, for all positive
integers `i, j, k`, the matrix multiplication tensor whose three wires have dimensions `i, j, k`
has asymptotic rank `exp ω(ln i, ln j, ln k)`.  The paper uses only its lower bound, `H_rect`. -/
def H_rect_full : Prop :=
  ∀ i j k : ℕ, 0 < i → 0 < j → 0 < k →
    (Tensor.mmTensor i j k : Tensor K (Fin 3)).asymptoticRank =
      Real.exp (ω (Real.log i) (Real.log j) (Real.log k))

/-- **(H13)** — the lower bound contained in the theorem
`OAI.LinearAlgebra.MatrixExponent.Rectangle.Consequences.minimum` of the Lean library accompanying
[N] (file `lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean` of [gr:OAILean]).

Paper (verbatim): "The theorem `OAI.LinearAlgebra.MatrixExponent.Rectangle.Consequences.minimum`
of the Lean library accompanying [N], in the file
`lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean` of [gr:OAILean].  It states
that over every field, for all positive integers `i,j,k`, the matrix multiplication tensor whose
three wires have dimensions `i,j,k` has asymptotic rank `exp ω(ln i, ln j, ln k)`.  We use only
the lower bound `≥ exp ω(ln i, ln j, ln k)` contained in this statement, and only for graphs with
`L(G) > maxcut(G)`."

Lean: following the rule for named hypotheses ("where the paper uses only a special case, the hypothesis is
that special case"), (H13) is the lower bound only, over the field `K`
(`H_rect_full K → H_rect K`).  The restriction "only for graphs with `L(G) > maxcut(G)`"
describes where it is used (Proposition 8.2) and is not part of the hypothesis. -/
def H_rect : Prop :=
  ∀ i j k : ℕ, 0 < i → 0 < j → 0 < k →
    Real.exp (ω (Real.log i) (Real.log j) (Real.log k)) ≤
      (Tensor.mmTensor i j k : Tensor K (Fin 3)).asymptoticRank

/-- **(H14)** — Zhou's quadratic mass inequality [gr:Zhou26, Lemma 5.1], the paper's Theorem 8.3.

Paper, (H14) (verbatim): "Zhou's quadratic mass inequality [gr:Zhou26, Lemma 5.1]
(Theorem 8.3 below), and, for one remark in Section 8.5, the bound `τ(K_N) ≤ N²/4` of
[gr:Zhou26, Theorem 4.10] from which it is derived."

Theorem 8.3 (verbatim): "For every spectral point `F` on a finite set `V` over any field,
`C(d_F) ≤ 1 = δ_F(V)`."

Lean: over the field `K`, for every finite `V` and spectral point `F` on `V`,
`C(d_F) ≤ 1` and `1 = δ_F(V)` (the second conjunct is a consequence of the definitions,
`Δ_V(2) = ⟨2⟩`, kept for literalness).  The remark's bound is the separate `H_zhou_KN`; no
formalized statement uses it. -/
def H_zhou : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : SpectralPoint K V),
    Cq (fun u v => F.d u v) ≤ 1 ∧ 1 = F.δ Finset.univ

/-- The second part of (H14), used only in a remark of §8.5 (not formalized):
`τ(K_N) ≤ N²/4` [gr:Zhou26, Theorem 4.10], over the field `K`, for the complete graph `K_N`
on `Fin N`. -/
def H_zhou_KN : Prop :=
  ∀ N : ℕ, tau K (⊤ : SimpleGraph (Fin N)) ≤ (N : ℝ) ^ 2 / 4

/-- **(H15)** — [WCLG26, Corollary 21] (version 1), in the special case stated by the paper.

Paper (verbatim): "[WCLG26, Corollary 21] (version 1), in the following special case.  Let `G`
consist of an odd cycle and of bipartite graphs attached to it, each sharing at most one vertex
with the cycle, with pairwise disjoint vertex sets off the cycle.  If some vertex of the cycle
meets no attached edge, then `τ(G) = L(G) = ω(|E|−2, 1, 1)`."

Lean: `c` is an odd cycle of `G` (a closed walk with `IsCycle` and odd length); `B i` (`i ∈ ι`)
are bipartite subgraphs of `G` (2-colourable); each meets the vertex set of the cycle in at most
one vertex; their vertex sets minus the cycle are pairwise disjoint; the edges of `G` are those of
the cycle and of the `B i`, and every vertex of `G` lies on the cycle or in some `B i` ("`G`
consists of …"); some vertex of the cycle is incident with no edge of any `B i`.  Then, over the
field `K`, `τ(G) = L(G)` and `L(G) = ω(|E| − 2, 1, 1)`. -/
def H_wclg : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (c : G.Walk u u) (ι : Type) [Fintype ι] (B : ι → G.Subgraph),
    c.IsCycle → Odd c.length →
    (∀ i, (B i).coe.Colorable 2) →
    (∀ i, ((B i).verts ∩ {v | v ∈ c.support}).Subsingleton) →
    (∀ i j, i ≠ j →
      Disjoint ((B i).verts \ {v | v ∈ c.support}) ((B j).verts \ {v | v ∈ c.support})) →
    G.edgeSet = {e | e ∈ c.edges} ∪ ⋃ i, (B i).edgeSet →
    (∀ v, v ∈ c.support ∨ ∃ i, v ∈ (B i).verts) →
    (∃ v ∈ c.support, ∀ i w, ¬ (B i).Adj v w) →
      tau K G = L G ∧ L G = ω ((G.edgeFinset.card : ℝ) - 2) 1 1

end CapsetPaper

end
