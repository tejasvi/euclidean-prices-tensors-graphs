module

public import CapsetPaper.PartII.Colour.Gap
public import CapsetPaper.PartII.Colour.Weights
public import CapsetPaper.PartII.Lemma85
public import CapsetPaper.Metric.Proof.RTree

/-!
# Theorem 8.23: the chain and the equivalences

"Lemma `gr:lem:cliquecover`, applied to the `t` triangles with weight `1`, gives
`κ_m(G) ≤ 9t/4`.  We have `L(G) ≤ κ(G)` by Lemma `gr:lem:tripod`, `κ(G) ≤ κ_P(G)` since
configurations in CAT(0) spaces are Ptolemaic [FLS07, Theorem 1.3], and `κ_P(G) ≤ κ_m(G)` by
definition.  A proper `3`-colouring … gives `L(G) ≥ ω(t,t,t) = 9t/4`.  Hence (i) implies (ii),
(ii) implies (iii), and (iii) implies (iv).  It remains to prove the last assertion, which also
shows that (iv) implies (i)."

* `L_le_kappa` — Lemma 8.5 (the paper's Lemma `gr:lem:tripod`): a tripod configuration in a metric
  tree (CAT(0), `Geom.RTree_CAT0_proof`) attains `L(G)`;
* `kappa_le_kappaP`, `kappaP_le_kappaM` — inclusions of the classes;
* `kappaM_le_cover` — `κ_m ≤ 9t/4` (`edgeSum_le_cover`);
* `theorem_8_23_chain : Theorem_8_23_chain`, `theorem_8_23_equiv : Theorem_8_23_equiv`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `L(G) ≤ κ(G)` for a graph with an edge (Lemma 8.5 and metric trees being CAT(0)). -/
theorem L_le_kappa (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    L G ≤ kappa G := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun π : V → Fin 3 => ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2))
  obtain ⟨Y, _, hT, x, -, hsum, hpos⟩ := lemma_8_5 V G hE π hπ.symm
  have hY : Geom.IsCAT0 Y := Geom.RTree_CAT0_proof Y hT
  have hcfg : IsCAT0Config (fun u v => dist (x u) (x v)) :=
    ⟨Y, inferInstance, hY, x, fun _ _ => rfl⟩
  have hL1 := one_le_L G hE
  have hC : 0 < Cq (fun u v => dist (x u) (x v)) := by
    by_contra hc
    push Not at hc
    nlinarith
  have hne : (fun u v => dist (x u) (x v)) ≠ 0 := by
    intro h0
    have h1 : edgeSum G (fun u v => dist (x u) (x v)) = 0 := by
      rw [h0]
      unfold edgeSum
      refine Finset.sum_eq_zero fun e _ => ?_
      induction e using Sym2.ind with
      | h u v => simp
    linarith
  have hL : L G = edgeSum G (fun u v => dist (x u) (x v)) / Cq (fun u v => dist (x u) (x v)) := by
    rw [hsum, mul_div_assoc, div_self hC.ne', mul_one]
  rw [hL]
  exact le_csSup (kappa_bddAbove G) ⟨_, hcfg, hne, rfl⟩

/-- Monotonicity of `kappaOver` in the class. -/
theorem kappaOver_mono (G : SimpleGraph V) [DecidableRel G.Adj] {cls cls' : (V → V → ℝ) → Prop}
    (hcls' : ∀ d, cls' d → IsPseudometric d) (h : ∀ d, cls d → cls' d) :
    kappaOver G cls ≤ kappaOver G cls' :=
  kappaOver_le G cls (fun d hd => hcls' d (h d hd)) (kappaOver_nonneg G cls' hcls')
    (fun d hd => edgeSum_le_kappaOver G cls' hcls' (h d hd))

/-- `κ(G) ≤ κ_P(G)`: CAT(0) configurations are Ptolemaic pseudometrics. -/
theorem kappa_le_kappaP (G : SimpleGraph V) [DecidableRel G.Adj] : kappa G ≤ kappaP G :=
  kappaOver_mono G (cls := IsCAT0Config) (cls' := fun d => IsPseudometric d ∧ IsPtolemaic d)
    (fun _ hd => hd.1)
    (fun _ hd => ⟨isPseudometric_of_cat0Config hd, isPtolemaic_of_cat0Config hd⟩)

/-- `κ_P(G) ≤ κ_m(G)`, by definition. -/
theorem kappaP_le_kappaM (G : SimpleGraph V) [DecidableRel G.Adj] : kappaP G ≤ kappaM G :=
  kappaOver_mono G (cls := fun d => IsPseudometric d ∧ IsPtolemaic d) (cls' := IsPseudometric)
    (fun _ hd => hd) (fun _ hd => hd.1)

/-- `κ_m(G) ≤ 9t/4` (clique cover with weight `1` on each triangle). -/
theorem kappaM_le_cover {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) : kappaM G ≤ 9 / 4 * (T.card : ℝ) :=
  kappaOver_le G IsPseudometric (fun _ hd => hd) (by positivity)
    (fun _ hd => edgeSum_le_cover hT hd)

/-- A decomposition into `t ≥ 1` triangles gives an edge. -/
theorem edgeFinset_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) (hT1 : 1 ≤ T.card) : G.edgeFinset.Nonempty := by
  obtain ⟨Q, hQ⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, b, c, hab, -, -, rfl⟩ := Finset.card_eq_three.1 (hT.card_eq_three Q hQ)
  exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 (hT.isClique _ hQ (by simp) (by simp) hab)⟩

/-- The chain `L ≤ κ ≤ κ_P ≤ κ_m ≤ 9t/4`. -/
theorem chain {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) (hT1 : 1 ≤ T.card) :
    L G ≤ kappa G ∧ kappa G ≤ kappaP G ∧ kappaP G ≤ kappaM G ∧
      kappaM G ≤ 9 / 4 * (T.card : ℝ) :=
  ⟨L_le_kappa G (edgeFinset_nonempty hT hT1), kappa_le_kappaP G, kappaP_le_kappaM G,
    kappaM_le_cover hT⟩

/-- Not `3`-colourable: `κ_P < 9t/4` (from the gap). -/
theorem kappaP_lt_of_not_colorable {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (Finset V)} (hT : IsTriangleDecomposition G T) (hT1 : 1 ≤ T.card)
    (hG : ¬ G.Colorable 3) : kappaP G < 9 / 4 * (T.card : ℝ) := by
  have h := theorem_8_23_gap V G T hT hT1 hG
  have ht : (0 : ℝ) < T.card := by exact_mod_cast hT1
  have : 0 < 1 / (200 * (T.card : ℝ) ^ 2) := by positivity
  linarith

end CapsetPaper.PartII.Colour

namespace CapsetPaper.PartII

open Colour

/-- **Theorem 8.23**, the chain `L(G) ≤ κ(G) ≤ κ_P(G) ≤ κ_m(G) ≤ 9t/4`. -/
theorem theorem_8_23_chain : Theorem_8_23_chain := by
  intro V _ _ G _ T hT hT1
  exact chain hT hT1

/-- **Theorem 8.23**, the equivalences (i) ⟺ (ii) ⟺ (iii) ⟺ (iv). -/
theorem theorem_8_23_equiv : Theorem_8_23_equiv := by
  intro V _ _ G _ T hT hT1
  obtain ⟨h1, h2, h3, h4⟩ := chain hT hT1
  have hlt := kappaP_lt_of_not_colorable hT hT1
  refine ⟨⟨fun hc => ?_, fun hL => ?_⟩, ⟨fun hc => ?_, fun hk => ?_⟩, ⟨fun hc => ?_, fun hk => ?_⟩⟩
  · have := L_ge_of_colorable hT hT1 hc
    linarith
  · by_contra hG
    linarith [hlt hG]
  · have := L_ge_of_colorable hT hT1 hc
    linarith
  · by_contra hG
    linarith [hlt hG]
  · have := L_ge_of_colorable hT hT1 hc
    linarith
  · by_contra hG
    linarith [hlt hG]

end CapsetPaper.PartII

end
