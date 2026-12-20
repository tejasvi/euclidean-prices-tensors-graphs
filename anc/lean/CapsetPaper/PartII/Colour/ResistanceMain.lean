module

public import CapsetPaper.PartII.Colour.OmegaMono
public import CapsetPaper.PartII.Colour.SubcubicRes
public import CapsetPaper.PartII.Statements

/-!
# Proposition 8.25, `Fact_subcubic_resistance`, and Corollary 8.28: proofs

* `fact_subcubic_resistance`: `vertexResistance X = edgeResistance X` for every subcubic graph `X`.
* `proposition_8_25`: uniform gap `10⁻⁶` for `κ_P(G)` on triangle-decomposed graphs and for
  `κ_P(Λ(X))` on class-two cubic graphs `X`.
* `proposition_8_25_tau_of`: the `τ(Λ(X)) ≤ 9n/4 - 10⁻⁶` assertion from `Proposition_8_4` (proved
  in package v2.4 as `CapsetPaper.prop_8_4`).
* `corollary_8_28`: for every cubic graph `X` on `n` vertices,
  `10⁻⁶ r(X) ≤ 9n/4 - κ_P(Λ(X)) ≤ 9n/4 - L(Λ(X)) ≤ 9/4 r(X)`.
* `corollary_8_28_tau_of`: the same bounds for `9n/4 - τ(Λ(X))` from `Proposition_8_2` and
  `Proposition_8_4` (proved in package v2.4 as `CapsetPaper.prop_8_2` and `CapsetPaper.prop_8_4`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

/-- `L ≥ 0` on every graph (constant colouring has zero cross-weights). -/
theorem L_nonneg_direct {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 0 ≤ L G := by
  have h := le_L G (fun _ => 0)
  have hz : ∀ i j : Fin 3, i ≠ j → crossWeight G (fun _ => 0) i j = 0 := by
    intro i j hij
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hij (h1.symm.trans h2)
      · exact hij (h2.symm.trans h1)
  rw [hz 0 1 (by decide), hz 0 2 (by decide), hz 1 2 (by decide)] at h
  have h0 : ω ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = 0 := by norm_num [ω]
  linarith

theorem isEmpty_edgeSet_direct {W : Type} (X : SimpleGraph W) [IsEmpty W] : IsEmpty X.edgeSet :=
  ⟨fun ⟨e, _⟩ => by induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩

theorem kappaP_and_L_empty {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W)
    [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] [IsEmpty W] :
    kappaP X.lineGraph = 0 ∧ L X.lineGraph = 0 ∧ X.lineGraph.Colorable 3 ∧
      edgeResistance X = 0 := by
  have := isEmpty_edgeSet_direct X
  have hk : kappaP X.lineGraph = 0 := by
    refine le_antisymm ?_ (kappaOver_nonneg_of X.lineGraph
      (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ h => h.1))
    refine kappaOver_le_of X.lineGraph (fun d => IsPseudometric d ∧ IsPtolemaic d)
      (fun _ h => h.1) le_rfl fun d _ => ?_
    have : X.lineGraph.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [edgeSum, this, Finset.sum_empty, zero_mul]
  have hL : L X.lineGraph = 0 :=
    le_antisymm (by rw [← hk]; exact L_le_kappaP_direct X.lineGraph) (L_nonneg_direct X.lineGraph)
  have hcol : X.lineGraph.Colorable 3 := ⟨SimpleGraph.Coloring.ofIsEmpty⟩
  have hr : edgeResistance X = 0 := by
    have h0 : edgeResistance X ≤ 0 := by
      refine Nat.sInf_le ⟨∅, rfl, ?_⟩
      have : IsEmpty (X.deleteEdges (∅ : Set (Sym2 W))).edgeSet :=
        isEmpty_edgeSet_direct _
      exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩
    omega
  exact ⟨hk, hL, hcol, hr⟩

end CapsetPaper.PartII.Colour

namespace CapsetPaper.PartII

open Colour

universe u

/-- In-text fact before Corollary 8.28 (`[FMS18, Theorem 7(iii)]`): for every subcubic graph `X`,
`vertexResistance X = edgeResistance X`. -/
theorem fact_subcubic_resistance : Fact_subcubic_resistance := by
  intro W _ _ X _ hsub
  exact le_antisymm (vertexResistance_le_edgeResistance X)
    (edgeResistance_le_vertexResistance X hsub)

/-- **Proposition 8.25** (the `κ_P` assertions). -/
theorem proposition_8_25 : Proposition_8_25 := by
  constructor
  · intro V _ _ G _ T hT _ hnc
    have h1 := kappaP_le_sub_betaTri hT
    have h2 : (1 : ℝ) ≤ (betaTri T : ℝ) := by
      exact_mod_cast one_le_betaTri_of_not_colorable hT hnc
    linarith
  · intro W _ _ X _ _ hX hnc
    have hT := isTriangleDecomposition_vstar X hX
    have hcard := card_vstarDecomp hX
    have h1 := kappaP_le_sub_betaTri hT
    have h2 : (1 : ℝ) ≤ (betaTri (vstarDecomp X) : ℝ) := by
      exact_mod_cast one_le_betaTri_of_not_colorable hT hnc
    rw [hcard] at h1
    linarith

/-- **Proposition 8.25** (the `τ` assertion, given `Proposition_8_4`). -/
theorem proposition_8_25_tau_of (h84 : Proposition_8_4.{u}) : Proposition_8_25_tau.{u} := by
  intro K _ hcalc hgeod hcat hzhou W _ _ X _ _ hX hnc
  have h1 := h84.1 K hcalc hgeod hcat hzhou X.edgeSet X.lineGraph
  have h2 := kappa_le_kappaP_direct X.lineGraph
  have h3 := proposition_8_25.2 W X hX hnc
  linarith

/-- **Corollary 8.28** (the `κ_P` and `L` assertions). -/
theorem corollary_8_28 : Corollary_8_28 := by
  intro W _ _ X _ _ hX
  rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp h0
    obtain ⟨hk, hL, -, hr⟩ := kappaP_and_L_empty X
    rw [h0, hk, hL, hr]
    norm_num
  · have hT := isTriangleDecomposition_vstar X hX
    have hcard := card_vstarDecomp hX
    have hT1 : 1 ≤ (vstarDecomp X).card := by rw [hcard]; exact hpos
    have h27 := proposition_8_27 X.edgeSet X.lineGraph (vstarDecomp X) hT hT1
    have hβ : betaTri (vstarDecomp X) = edgeResistance X := by
      rw [betaTri_vstarDecomp_eq_vertexResistance X hX,
        fact_subcubic_resistance W X (fun v => by rw [hX.degree_eq v])]
    rw [hcard, hβ] at h27
    exact h27

/-- **Corollary 8.28** (the `τ` assertion, given `Proposition_8_2` and `Proposition_8_4`). -/
theorem corollary_8_28_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Corollary_8_28_tau.{u} := by
  intro K _ hcalc hgeod hcat hrect hzhou W _ _ X _ _ hX
  have hup := h84.1 K hcalc hgeod hcat hzhou X.edgeSet X.lineGraph
  have hlo := h82.1 K hrect X.edgeSet X.lineGraph
  have hkk := kappa_le_kappaP_direct X.lineGraph
  have h28 := corollary_8_28 W X hX
  exact ⟨by linarith [h28.1], by linarith [h28.2.2]⟩

end CapsetPaper.PartII
