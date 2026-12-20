module

public import CapsetPaper.PartII.KsDecomp.HypSpace
public import CapsetPaper.PartII.Clique.Defs
public import CapsetPaper.PartII.NegType.Defs
public import CapsetPaper.PartII.LineHard.Defs

/-!
# Odd clique decompositions beyond triangles (statements)

Statements for the `K_s`-decomposition phase-transition results (odd `s ≥ 3`):
* `Lemma_Ks_StrictNegType`: real Hilbert spaces, real trees (`Geom.IsRTree`), and real hyperbolic
  spaces `HypSpace N` (`N ≥ 1`) are of strict negative type.
* `Theorem_Ks_StrictNegType_Equiv`: strict-negative-type `K_s`-converse and six-way equivalence
  among `L`, `κ_tree`, `κ_Hilb`, `κ_ℍ`, constant ordered profiles, and constant balanced
  `3`-profiles.
* `Corollary_Ks_J73`: `κ_tree`, `κ_Hilb`, `κ_ℍ`, and `L` of `J(7, 3)` are strictly below
  `525 / 4 = SDP(J(7, 3)) = κ_m(J(7, 3))`.
* `Corollary_Ks_LineOdd`: odd-`s`-regular line-graph characterization via three balanced
  `m_i`-factors, forcing an odd `k`-factor with `1 ≤ k ≤ (s - 1) / 2`.
* `Lemma_Ks_TriangleFreeQuad`: triangle-free quadratic incidence bound
  `∑ y_v² − β ∑ λ_e² ≤ 1 − (β − 1) / s`.
* `Proposition_Ks_CubicalCAT0`: CAT(0) cubical complex `K_H` realizing `{2 r, r √2}` for every
  finite simple graph `H`, yielding `κ(Λ(X)) = κ_P(Λ(X)) = (s² / 4) |V(X)|` for every nonempty
  triangle-free `s`-regular graph `X` (`s ≥ 5`).
* `Proposition_Ks_StarProd`: attainment of `(s² / 4) |V(X)|` inside a finite `ℓ₂`-product of metric
  stars for every nonempty triangle-free `s`-regular graph `X` (`s ≥ 7`).
* `Theorem_Ks_ConverseFailure`: explicit connected triangle-free `s`-regular graphs `X_s` on
  `t_s = 5 a s + 1` vertices (`t_5 = 76`, `t_7 = 176`) with no odd `k`-factor (`1 ≤ k < s`),
  showing `L, κ_tree, κ_Hilb, κ_ℍ < (s² / 4) t_s = κ = κ_P` for every odd `s ≥ 5`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset BigOperators CapsetPaper CapsetPaper.PartII.KsDecomp

/-! ## Metric classes and strict negative type -/

/-- Predicate that a metric space `(Y, dist)` is of strict negative type: for every finite set
`S ⊆ Y` and every signed weight `w : Y → ℝ` with `∑ x ∈ S, w x = 0`,
`∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y ≤ 0`, with equality iff `w` vanishes on `S`. -/
def IsStrictNegType (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (S : Finset Y) (w : Y → ℝ), (∑ x ∈ S, w x = 0) →
    (∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y ≤ 0) ∧
    (∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y = 0 → ∀ x ∈ S, w x = 0)

/-- Pseudometric `d` on `V` is induced by a configuration in a real tree (`Geom.IsRTree`). -/
def IsTreeConfig {V : Type} (d : V → V → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y), Geom.IsRTree Y ∧ ∃ x : V → Y, ∀ u v, d u v = dist (x u) (x v)

/-- Pseudometric `d` on `V` is induced by a configuration in a real Hilbert space. -/
def IsHilbConfig {V : Type} (d : V → V → ℝ) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y),
    ∃ x : V → Y, ∀ u v, d u v = dist (x u) (x v)

/-- Pseudometric `d` on `V` is induced by a configuration in a real hyperbolic space `ℍ^N`
(`N ≥ 2`). -/
def IsHypConfig {V : Type} (d : V → V → ℝ) : Prop :=
  ∃ (N : ℕ), 2 ≤ N ∧ ∃ x : V → HypSpace N, ∀ u v, d u v = dist (x u) (x v)

/-- `κ_tree(G)`: supremum of `edgeSum G d / Cq d` over nonzero real-tree configurations. -/
noncomputable def kappaTree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOver G IsTreeConfig

/-- `κ_Hilb(G)`: supremum of `edgeSum G d / Cq d` over nonzero Hilbert-space configurations. -/
noncomputable def kappaHilb {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOver G IsHilbConfig

/-- `κ_ℍ(G)`: supremum of `edgeSum G d / Cq d` over nonzero hyperbolic configurations (`N ≥ 2`). -/
noncomputable def kappaHyp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOver G IsHypConfig

/-- `G` has no isolated vertices. -/
def HasNoIsolated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : V, G.Adj v w

/-- Existence of a map `φ : V → Fin r` (`3 ≤ r ≤ s`) giving every clique `Q ∈ T` the exact same
ordered profile `k : Fin r → ℕ` with `1 ≤ k i ≤ (s - 1) / 2`. -/
def HasConstOrderedProfile {V : Type} [DecidableEq V] (T : Finset (Finset V)) (s : ℕ) : Prop :=
  ∃ (r : ℕ) (φ : V → Fin r) (k : Fin r → ℕ),
    3 ≤ r ∧ r ≤ s ∧
    (∀ i : Fin r, 1 ≤ k i ∧ 2 * k i < s) ∧
    ∀ Q ∈ T, ∀ i : Fin r, (Q.filter (fun v => φ v = i)).card = k i

/-- Existence of a map `π : V → Fin 3` giving every clique `Q ∈ T` the exact same ordered balanced
`3`-profile `m : Fin 3 → ℕ` with `1 ≤ m i ≤ (s - 1) / 2`. -/
def HasConstBalanced3Profile {V : Type} [DecidableEq V] (T : Finset (Finset V)) (s : ℕ) : Prop :=
  ∃ (π : V → Fin 3) (m : Fin 3 → ℕ),
    (∀ i : Fin 3, 1 ≤ m i ∧ 2 * m i < s) ∧
    ∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = m i

/-- Vertex marginal `y_v = ∑_{e ∋ v} λ_e` for an edge distribution `λ : X.edgeSet → ℝ`. -/
noncomputable def edgeMarginal {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (lam : X.edgeSet → ℝ) (v : W) : ℝ :=
  ∑ e ∈ (Finset.univ : Finset X.edgeSet).filter (fun e => v ∈ e.1), lam e

/-- Quadratic incidence functional `∑_v y_v² − β ∑_e λ_e²` of Lemma 2.1. -/
noncomputable def incQuad {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (β : ℝ) (lam : X.edgeSet → ℝ) : ℝ :=
  (∑ v : W, edgeMarginal X lam v ^ 2) - β * ∑ e : X.edgeSet, lam e ^ 2

/-- Vertex count `t_s = 5 a s + 1` of Construction 3.3 for odd `s ≥ 5`, where `a = (s+1)/2` if
`s ≡ 1 (mod 4)` and `a = (s+3)/2` if `s ≡ 3 (mod 4)`. -/
def noOddKFactorOrder (s : ℕ) : ℕ :=
  let a := if s % 4 = 1 then (s + 1) / 2 else (s + 3) / 2
  5 * a * s + 1

/-! ## Exported Theorem Statements -/

/-- **Strict negative type of Hilbert, real-tree, and hyperbolic spaces**:
Every real Hilbert space, every real tree (`Geom.IsRTree`), and every real hyperbolic space
`HypSpace N` (`N ≥ 1`) is of strict negative type. -/
def Lemma_Ks_StrictNegType : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H], IsStrictNegType H) ∧
  (∀ (T : Type) [MetricSpace T], Geom.IsRTree T → IsStrictNegType T) ∧
  (∀ (N : ℕ), 1 ≤ N → IsStrictNegType (HypSpace N))

/-- **Strict-negative-type `K_s`-converse and six-way equivalence**:
For any finite simple graph `G` without isolated vertices whose edges partition into `t ≥ 1`
cliques `T` of odd size `s ≥ 3`:
1. Any map `f : V → Y` into a strict-negative-type metric space attaining
   `edgeSum G d = (s² / 4) t · Cq d` (`d ≠ 0`) forces all cliques `Q ∈ T` to have the exact same
   pushforward multiplicity `k_p = |Q ∩ f⁻¹(p)|` for every `p ∈ f(V)`, with `1 ≤ k_p ≤ (s - 1)/2`
   and `3 ≤ |f(V)| ≤ s`;
2. `L(G) = (s² / 4) t`, `κ_tree(G) = (s² / 4) t`, `κ_Hilb(G) = (s² / 4) t`,
   `κ_ℍ(G) = (s² / 4) t`, `HasConstOrderedProfile T s`, and `HasConstBalanced3Profile T s` are all
   equivalent. -/
def Theorem_Ks_StrictNegType_Equiv : Prop := by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (T : Finset (Finset V)) (s : ℕ),
      HasNoIsolated G → IsCliquePartition G T s → T.Nonempty → 3 ≤ s → Odd s →
      (∀ (Y : Type) [MetricSpace Y], IsStrictNegType Y →
        ∀ (f : V → Y),
          let d : V → V → ℝ := fun u v => dist (f u) (f v)
          d ≠ 0 → edgeSum G d = (s : ℝ) ^ 2 / 4 * (T.card : ℝ) * Cq d →
          let S : Finset Y := Finset.univ.image f
          3 ≤ S.card ∧ S.card ≤ s ∧
          (∀ Q₁ ∈ T, ∀ Q₂ ∈ T, ∀ p ∈ S,
            (Q₁.filter (fun v => f v = p)).card = (Q₂.filter (fun v => f v = p)).card) ∧
          (∀ Q ∈ T, ∀ p ∈ S,
            1 ≤ (Q.filter (fun v => f v = p)).card ∧ 2 * (Q.filter (fun v => f v = p)).card < s)) ∧
      ((L G = (s : ℝ) ^ 2 / 4 * (T.card : ℝ) ↔ kappaTree G = (s : ℝ) ^ 2 / 4 * (T.card : ℝ)) ∧
       (kappaTree G = (s : ℝ) ^ 2 / 4 * (T.card : ℝ) ↔ kappaHilb G = (s : ℝ) ^ 2 / 4 * (T.card : ℝ)) ∧
       (kappaHilb G = (s : ℝ) ^ 2 / 4 * (T.card : ℝ) ↔ kappaHyp G = (s : ℝ) ^ 2 / 4 * (T.card : ℝ)) ∧
       (kappaHyp G = (s : ℝ) ^ 2 / 4 * (T.card : ℝ) ↔ HasConstOrderedProfile T s) ∧
       (HasConstOrderedProfile T s ↔ HasConstBalanced3Profile T s))

/-- **Johnson graph `J(7, 3)` strict-negative-type separation**:
`L(J(7, 3))`, `κ_tree(J(7, 3))`, `κ_Hilb(J(7, 3))`, and `κ_ℍ(J(7, 3))` are all strictly less
than `525 / 4 = SDP(J(7, 3)) = κ_m(J(7, 3))`. -/
def Corollary_Ks_J73 : Prop :=
  L (johnson3 7) < 525 / 4 ∧
  kappaTree (johnson3 7) < 525 / 4 ∧
  kappaHilb (johnson3 7) < 525 / 4 ∧
  kappaHyp (johnson3 7) < 525 / 4 ∧
  SDP (johnson3 7) = 525 / 4 ∧
  kappaM (johnson3 7) = 525 / 4

/-- **Odd-regular line-graph factor criterion**:
For every finite nonempty `s`-regular simple graph `X` (`s ≥ 3` odd), each of `L(Λ(X))`,
`κ_tree(Λ(X))`, `κ_Hilb(Λ(X))`, and `κ_ℍ(Λ(X))` equals `(s² / 4) |W|` iff `E(X)` partitions into
three edge-disjoint `m_i`-factors with `m_1 + m_2 + m_3 = s` and `1 ≤ m_i ≤ (s - 1)/2`; in
particular, equality implies that `X` admits a `k`-factor for some odd `k` with `1 ≤ k ≤ (s - 1)/2`. -/
def Corollary_Ks_LineOdd : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] (s : ℕ),
    3 ≤ s → Odd s → X.IsRegularOfDegree s →
    let val : ℝ := (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ)
    let hasThreeFactors : Prop :=
      ∃ (m : Fin 3 → ℕ) (F : Fin 3 → SimpleGraph W) (_ : ∀ i, DecidableRel (F i).Adj),
        (∀ i, 1 ≤ m i ∧ 2 * m i < s) ∧ (∑ i : Fin 3, m i = s) ∧
        (∀ i, IsDFactor X (F i) (m i)) ∧
        (∀ u v, X.Adj u v → ∃! i : Fin 3, (F i).Adj u v)
    (L X.lineGraph = val ↔ kappaTree X.lineGraph = val) ∧
    (kappaTree X.lineGraph = val ↔ kappaHilb X.lineGraph = val) ∧
    (kappaHilb X.lineGraph = val ↔ kappaHyp X.lineGraph = val) ∧
    (kappaHyp X.lineGraph = val ↔ hasThreeFactors) ∧
    (hasThreeFactors → ∃ k : ℕ, Odd k ∧ 1 ≤ k ∧ 2 * k < s ∧
      ∃ (F : SimpleGraph W) (_ : DecidableRel F.Adj), IsDFactor X F k)

/-- **Triangle-free quadratic incidence lemma**:
For every finite simple triangle-free graph `X` with `X.edgeFinset.Nonempty`, maximum degree
`≤ s`, and `1 < β ≤ s`, every probability vector `λ` on `E(X)` satisfies
`∑_v y_v² − β ∑_e λ_e² ≤ 1 − (β − 1) / s`, with equality attained whenever `X` has a vertex of
degree `s` (witnessed in the proof by the uniform distribution on that vertex star). -/
def Lemma_Ks_TriangleFreeQuad : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    (s : ℕ) (β : ℝ),
    X.CliqueFree 3 → X.edgeFinset.Nonempty → (∀ v, X.degree v ≤ s) → 1 < β → β ≤ (s : ℝ) →
    (∀ lam ∈ probVec X.edgeSet, incQuad X β lam ≤ 1 - (β - 1) / (s : ℝ)) ∧
    (∀ v₀ : W, X.degree v₀ = s →
      ∃ lam ∈ probVec X.edgeSet, incQuad X β lam = 1 - (β - 1) / (s : ℝ))

/-- **Cubical CAT(0) complex `K_H` and universal CAT(0)/Ptolemaic attainment (`s ≥ 5`)**:
1. For every finite simple graph `H` on `W` and `r > 0`, there is a CAT(0) space `(Y, dist)` and a
   map `p : W → Y` realizing exact two-distance values `2 r` on edges of `H` and `r √2` on
   distinct non-edges;
2. Consequently, every nonempty finite simple triangle-free `s`-regular graph `X` (`s ≥ 5`)
   satisfies `κ(Λ(X)) = κ_P(Λ(X)) = (s² / 4) |W|`. -/
def Proposition_Ks_CubicalCAT0 : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℝ), 0 < r →
    ∃ (Y : Type) (_ : MetricSpace Y), Geom.IsCAT0 Y ∧
      ∃ p : W → Y, ∀ u v : W,
        dist (p u) (p v) = if u = v then 0 else if H.Adj u v then 2 * r else r * Real.sqrt 2) ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] (s : ℕ),
    5 ≤ s → X.CliqueFree 3 → X.IsRegularOfDegree s →
    kappa X.lineGraph = (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ) ∧
    kappaP X.lineGraph = (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ))

/-- **Star-product CAT(0) attainment for all `s ≥ 7`**:
For every nonempty finite simple triangle-free `s`-regular graph `X` (`s ≥ 7`), the exact value
`(s² / 4) |W|` is attained by a configuration inside a finite `ℓ₂`-product of metric stars
`WithLp 2 (W → metricStar s r)` (which is `Geom.IsCAT0`), with `Cq d = 1`. -/
def Proposition_Ks_StarProd : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] (s : ℕ),
    7 ≤ s → X.CliqueFree 3 → X.IsRegularOfDegree s →
    let r : ℝ := (s : ℝ) / (2 * Real.sqrt 6 * ((s : ℝ) - 1))
    Geom.IsCAT0 (WithLp 2 (W → metricStar s r)) ∧
    ∃ (p : X.edgeSet → WithLp 2 (W → metricStar s r)),
      let d : X.edgeSet → X.edgeSet → ℝ := fun e f => dist (p e) (p f)
      d ≠ 0 ∧ Cq d = 1 ∧ edgeSum X.lineGraph d = (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ)

/-- **Sharp failure of both CAT(0) and Ptolemaic converses for every odd `s ≥ 5`**:
For every odd `s ≥ 5`, there exists a connected simple triangle-free `s`-regular graph `X` on
`t_s = noOddKFactorOrder s` vertices (`t_5 = 76`, `t_7 = 176`) having no odd `k`-factor for any
`1 ≤ k < s`, such that
`L(Λ(X)), κ_tree(Λ(X)), κ_Hilb(Λ(X)), κ_ℍ(Λ(X)) < (s² / 4) t_s = κ(Λ(X)) = κ_P(Λ(X))`. -/
def Theorem_Ks_ConverseFailure : Prop :=
  ∀ s : ℕ, 5 ≤ s → Odd s →
    let t := noOddKFactorOrder s
    ∃ (X : SimpleGraph (Fin t)) (_ : DecidableRel X.Adj) (_ : DecidableRel X.lineGraph.Adj),
      X.Connected ∧ X.CliqueFree 3 ∧ X.IsRegularOfDegree s ∧
      (∀ k : ℕ, Odd k → 1 ≤ k → k < s →
        ¬ ∃ (F : SimpleGraph (Fin t)) (_ : DecidableRel F.Adj), IsDFactor X F k) ∧
      L X.lineGraph < (s : ℝ) ^ 2 / 4 * (t : ℝ) ∧
      kappaTree X.lineGraph < (s : ℝ) ^ 2 / 4 * (t : ℝ) ∧
      kappaHilb X.lineGraph < (s : ℝ) ^ 2 / 4 * (t : ℝ) ∧
      kappaHyp X.lineGraph < (s : ℝ) ^ 2 / 4 * (t : ℝ) ∧
      kappa X.lineGraph = (s : ℝ) ^ 2 / 4 * (t : ℝ) ∧
      kappaP X.lineGraph = (s : ℝ) ^ 2 / 4 * (t : ℝ)

end CapsetPaper.PartII
