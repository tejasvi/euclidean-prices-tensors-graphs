import CapsetPaper.OAIBridge.Defs

/-!
# Further OpenAI statements, restated in Paper II's language

The OpenAI definitions and theorems used for (H5), (H7), (H9), restated with the dictionary of
`Defs.lean` (OpenAI's files read as text only; nothing imported).  As there, every theorem is
restated for spaces in `Type` (a special case), and OpenAI's spectral points occur in these statements only
through `OAISpp.normalized` (as `OAISpectralPoint`, `Defs.lean`).  OpenAI files read at
`openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`; line numbers refer to that commit.
-/

namespace CapsetPaper.OAIBridge

open Tensor NNReal
open scoped RealInnerProductSpace

universe u

variable {K : Type u} [Field K]

namespace OAISpp

open Classical in
/-- OpenAI's `SpectralPlacementPrices.diagonal S` (`SpectralBooks/SpectralDiagonal.lean:26-28`):
the price of the binary diagonal at the enumeration `S.equivFin.symm` of a nonempty finite set,
and `0` on `∅`. -/
noncomputable def diagonal {X : Type} [MetricSpace X] (P : OAISpp K X) (S : Finset X) : ℝ :=
  if S.Nonempty then P.price (rawDiagonal (Fin S.card) K (Fin 2)) (fun i => (S.equivFin.symm i).val)
  else 0

end OAISpp

/-- OpenAI's `PriceEmbedding P Q` (`SpectralBooks/GeodesicExtensionTower.lean:23-28`): an isometry
preserving the prices of all placed tensors. -/
structure OAIPriceEmbedding {X Y : Type} [MetricSpace X] [MetricSpace Y] (P : OAISpp K X)
    (Q : OAISpp K Y) where
  /-- the map -/
  map : X → Y
  /-- it is an isometry -/
  isometry : Isometry map
  /-- it preserves all prices -/
  price : ∀ {I : Type} [Fintype I] (T : Tensor K I) (p : I → X), Q.price T (map ∘ p) = P.price T p

/-- OpenAI's `CATZero.segment h x y := (h x y).choose`
(`OAI/Geometry/HyperbolicGroups/CATZero.lean:18`). -/
noncomputable def oaiSegment {X : Type*} [MetricSpace X] (h : OAICATZero X) (x y : X) : ℝ → X :=
  (h x y).choose

/-- OpenAI's `SpectralPlacementPrices.JointlyConvexDiagonal P hX` (`SpectralFlatLaw.lean:47-50`). -/
def OAISpp.JointlyConvexDiagonal {X : Type} [MetricSpace X] (P : OAISpp K X) (hX : OAICATZero X) :
    Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p q : I → X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    P.price (rawDiagonal I K (Fin 2)) (fun i => oaiSegment hX (p i) (q i) t) ≤
      (1 - t) * P.price (rawDiagonal I K (Fin 2)) p + t * P.price (rawDiagonal I K (Fin 2)) q

/-- OpenAI's `support S hS u = S.sup' hS (fun x => ⟪u, x⟫)` (`SpectralBooks/Width.lean:29-30`). -/
noncomputable def oaiSupport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x => ⟪u, x⟫)

/-- OpenAI's `meanWidth S hS = √(2π) · ∫ u, support S hS u ∂(stdGaussian E)`
(`SpectralBooks/Width.lean:71-72`). -/
noncomputable def oaiMeanWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (S : Finset E) (hS : S.Nonempty) :
    ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, oaiSupport S hS u ∂(ProbabilityTheory.stdGaussian E)

/-- OpenAI's `SpectralPlacementPrices.exists_complete_catZero_extension`
(`SpectralBooks/Theorem.lean:69-74`): a spectral space has a complete CAT(0) extension preserving
all its placement prices (OpenAI: `X Y : Type u`; here `u = 0`). -/
def OAI_exists_complete_catZero_extension (K : Type u) [Field K] : Prop :=
  ∀ (X : Type) [MetricSpace X] (P : OAISpp K X), ∃ (Y : Type) (_ : MetricSpace Y) (Q : OAISpp K Y),
    Nonempty (OAIPriceEmbedding P Q) ∧ CompleteSpace Y ∧ OAICATZero Y

/-- OpenAI's `SpectralPlacementPrices.joint_convexity` (`SpectralBooks/JointConvexity.lean:22-31`).
(OpenAI opens `Classical`; the decidable equality on `I`, used for the finite type `I → Bool`, is an
explicit binder here.) -/
def OAI_joint_convexity (K : Type u) [Field K] : Prop :=
  ∀ (X : Type) [MetricSpace X] (P : OAISpp K X) {I : Type} [Fintype I] [DecidableEq I]
    (T : Tensor K I) (a z b : I → X) (t : I → ℝ), (∀ i, t i ∈ Set.Icc 0 1) →
    (∀ i, dist (z i) (a i) = t i * dist (a i) (b i)) →
    (∀ i, dist (z i) (b i) = (1 - t i) * dist (a i) (b i)) →
    ∀ μ : (I → Bool) → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
    (∀ i, (∑ x, if x i then μ x else 0) = t i) →
    P.price T z ≤ ∑ x : I → Bool, μ x * P.price T (fun i => if x i then b i else a i)

/-- OpenAI's `SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction`
(`SpectralBooks/PlacedDiagonal.lean:43-49`), with its premise `hraw : RawDiagonalJointConvexity K`
discharged by OpenAI's theorem `SiteTensor.rawDiagonalJointConvexity K`
(`SpectralBooks/BinaryJointConvexity.lean:36`). -/
def OAI_binaryDiagonal_fraction (K : Type u) [Field K] : Prop :=
  ∀ (X : Type) [MetricSpace X] (P : OAISpp K X) {I : Type} [Fintype I] [Nonempty I]
    (p m q : I → X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    (∀ i, dist (m i) (p i) = t * dist (p i) (q i)) →
    (∀ i, dist (m i) (q i) = (1 - t) * dist (p i) (q i)) →
    P.price (rawDiagonal I K (Fin 2)) m ≤
      (1 - t) * P.price (rawDiagonal I K (Fin 2)) p + t * P.price (rawDiagonal I K (Fin 2)) q

open Classical in
/-- OpenAI's `SpectralPlacementPrices.flatDiagonalLaw_chart` (`SpectralBooks/SpectralFlatLaw.lean:98-104`),
with its section variables `{X : Type} [MetricSpace X] (P) (hX : CATZero X)` and
`{E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
[BorelSpace E]`. -/
def OAI_flatDiagonalLaw_chart (K : Type u) [Field K] : Prop :=
  ∀ (X : Type) [MetricSpace X] (P : OAISpp K X) (hX : OAICATZero X), P.JointlyConvexDiagonal hX →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (C : Set E), Convex ℝ C → ∀ e : E → X,
      (∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) →
      ∀ (S : Finset E) (hS : S.Nonempty), (S : Set E) ⊆ C →
        P.diagonal (S.image e) = oaiMeanWidth S hS

/-- OpenAI's `matrix_spectral_plane` (`SpectralBooks/EveryField.lean:66-69`). -/
def OAI_matrix_spectral_plane (K : Type u) [Field K] : Prop :=
  ∃ P : OAISpp K (EuclideanSpace ℝ (Fin 2)),
    ∀ {I : Type} [Fintype I] (T : Tensor K I), ConvexOn ℝ Set.univ (P.price T)

end CapsetPaper.OAIBridge
