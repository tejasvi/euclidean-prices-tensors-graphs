module

public import CapsetPaper.PartII.Statements
public import CapsetPaper.PartII.Defs

/-!
# Section 8.7: Odd-cycle Ptolemaic bound (Theorem 8.31, Corollary 8.32) and discharge of `(H15)` (`H_wclg`)

Statements for the general odd-cycle bound and degree-2 bipartite-deletion equality:
* `Theorem_8_31` (Theorem 8.31 / `gr:thm:degtwo`): for every finite simple graph `G` with `N` edges
  containing an odd cycle, every Ptolemaic pseudometric `d` satisfies `edgeSum G d ≤ L_N * Cq d`
  (`L_N = N − 1 + 1 / (4 (N − 2)) = ω(N − 2, 1, 1)`), so `kappaP G ≤ L_N`; moreover, unless `G` is
  `K₃ ⊔ K₂` plus isolated vertices, it suffices that Ptolemy's inequality holds on quadruples
  containing one longest edge of `G`.
* `Corollary_8_32` (Corollary 8.32, unconditional part): if `G` contains an odd cycle and has a
  vertex `c` of degree `2` such that `G − c` is bipartite, then `L G = kappa G = kappaP G = L_N`.
* `Corollary_8_32_tau` (Corollary 8.32, spectral `τ` part): under `H_calc`, `H_geod`, `H_cat`,
  `H_rect`, and `H_zhou`, `tau K G ≤ L_N` for every non-bipartite `G`, with
  `tau K G = L G = kappaP G = L_N` whenever `G` has a degree-2 vertex `c` with `G − c` bipartite.
* `Theorem_H15_Discharge`: discharges the named external hypothesis `H_wclg K` (`(H15)`) over every
  field `K` from `H_calc K`, `H_geod K`, `H_cat K`, `H_rect K`, and `H_zhou K`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset CapsetPaper

universe u

/-! ## Helper definitions (no bold markup in docstrings) -/

/-- The general odd-cycle bound `L_N = N − 1 + 1 / (4 (N − 2))` for a graph with `N` edges
(equals `ω(N − 2, 1, 1)` for `N ≥ 3`). -/
noncomputable def oddCycleBound (N : ℕ) : ℝ :=
  (N : ℝ) - 1 + 1 / (4 * ((N : ℝ) - 2))

/-- Single-longest-edge Ptolemaic condition `(H_G)` of Theorem 8.31: `d` is a pseudometric on `V`,
and there exists an edge `u ~ v` of `G` achieving `max_{a ~ b} d(a, b)` such that Ptolemy's
inequality holds on every quadruple `{u, v, x, y}` in all three pairings. -/
def IsLongestEdgePtolemaic {V : Type*} (G : SimpleGraph V) (d : V → V → ℝ) : Prop :=
  IsPseudometric d ∧
  ∃ u v : V, G.Adj u v ∧ (∀ a b : V, G.Adj a b → d a b ≤ d u v) ∧
    ∀ x y : V,
      d u v * d x y ≤ d u x * d v y + d u y * d v x ∧
      d u x * d v y ≤ d u v * d x y + d u y * d v x ∧
      d u y * d v x ≤ d u v * d x y + d u x * d v y

/-! ## Exported Theorem Statements -/

/-- **General odd-cycle Ptolemaic bound (Theorem 8.31)**:
For every finite simple graph `G` with `N` edges containing an odd cycle, every Ptolemaic
pseudometric `d` on `V` satisfies `edgeSum G d ≤ oddCycleBound N * Cq d` (so
`kappaP G ≤ oddCycleBound N`). Moreover, unless the non-isolated part of `G` is isomorphic to
`K₃ ⊔ K₂`, it suffices that `IsLongestEdgePtolemaic G d` holds. -/
def Theorem_8_31 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length) →
    let N := G.edgeFinset.card
    (∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d →
      edgeSum G d ≤ oddCycleBound N * Cq d) ∧
    kappaP G ≤ oddCycleBound N ∧
    (¬ Nonempty (G.induce (nonIsolated G) ≃g graphK3K2) →
      ∀ d : V → V → ℝ, IsLongestEdgePtolemaic G d →
        edgeSum G d ≤ oddCycleBound N * Cq d)

/-- **Degree-2 bipartite-deletion equality (Corollary 8.32, geometric part)**:
If a finite simple graph `G` contains an odd cycle and has a vertex `c` of degree `2` such that
`G − c` is bipartite (`2`-colourable), then
`L G = kappa G = kappaP G = oddCycleBound G.edgeFinset.card`. -/
def Corollary_8_32 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length) →
    (∃ v : V, (G.neighborFinset v).card = 2 ∧ (G.induce {x : V | x ≠ v}).Colorable 2) →
    let N := G.edgeFinset.card
    L G = oddCycleBound N ∧ kappa G = oddCycleBound N ∧ kappaP G = oddCycleBound N

/-- **Degree-2 bipartite-deletion equality (Corollary 8.32, spectral `τ` part)**:
Over every field `K` satisfying `H_calc K`, `H_geod K`, `H_cat K`, `H_rect K`, and `H_zhou K`,
every finite simple graph `G` containing an odd cycle satisfies
`tau K G ≤ oddCycleBound G.edgeFinset.card`; if in addition `G` has a vertex `v` of degree `2`
such that `G − v` is bipartite, then
`tau K G = L G = kappaP G = oddCycleBound G.edgeFinset.card`. -/
def Corollary_8_32_tau : Prop :=
  ∀ (K : Type u) [Field K],
    H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length) →
      let N := G.edgeFinset.card
      tau K G ≤ oddCycleBound N ∧
      ((∃ v : V, (G.neighborFinset v).card = 2 ∧ (G.induce {x : V | x ≠ v}).Colorable 2) →
        tau K G = L G ∧ L G = kappaP G ∧ kappaP G = oddCycleBound N)

/-- **Discharge of external hypothesis `(H15)` (`H_wclg`)**:
Over every field `K` satisfying `H_calc K`, `H_geod K`, `H_cat K`, `H_rect K`, and `H_zhou K`,
the hypothesis `H_wclg K` holds unconditionally as a corollary of Theorem 8.31 and Corollary 8.32. -/
def Theorem_H15_Discharge : Prop :=
  ∀ (K : Type u) [Field K],
    H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    H_wclg K

end CapsetPaper.PartII
