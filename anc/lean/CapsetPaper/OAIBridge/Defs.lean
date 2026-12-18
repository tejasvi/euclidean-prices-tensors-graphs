import CapsetPaper.Hyp.PartI
import CapsetPaper.OAIBridge.OAIPoint

/-!
# OpenAI's SpectralBooks notions, restated in Paper II's language

Paper II (`CapsetPaper`) assumes the external results (H1)–(H12) as named `Prop`s
(`CapsetPaper/Hyp/PartI.lean`).  The Lean library of github.com/openai/math states versions of
several of them in its own framework (`OAI.LinearAlgebra.SpectralBooks`).  This file restates,
in Paper II's vocabulary, the OpenAI definitions and theorems used to derive (H5)–(H7) and (H9).
Nothing here is imported from OpenAI; the OpenAI files were read as text only, at
`openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`; all cited line
numbers refer to that commit.

Dictionary (OpenAI → Paper II):
* `SiteTensor.Raw.{0} I K` (fields `Leg`, `finiteLeg`, `coeff`) → `Tensor K I` (`idx`, `fintype`,
  `coeff`): the same structure.
* `Raw.group T σ` → `T.group σ`: the same formula (`SpectralSpace.lean:25-28` vs
  `CapsetPaper/Tensor/Basic.lean`).
* `Raw.diagonal I K α` (`SiteTensor/Raw.lean:70-71`) → `rawDiagonal I K α` below (the same
  formula; for `α = Fin 2` it equals Paper II's `unit 2`, `rawDiagonal_two` in `B2.lean`).
* `T.coeff = 0`, `T.coeff ≠ 0` → the same (`Tensor.Nonzero T ↔ T.coeff ≠ 0`).
* An OpenAI spectral point `φ ∈ normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)`,
  evaluated as `φ.val (ofRaw T)`, is restated as `φ : OAISpectralPoint K I`, evaluated as
  `φ.toFun T` (`OAIPoint.lean`: such `φ` presented by their values on representatives, with OpenAI's
  `Raw.zero`, `Raw.one`, `Raw.add` and `Raw.Restricts` restated verbatim and `Raw.mul` identified with
  Paper II's `tmul`, the same formula).  Bridge B0
  (`B0.lean`) proves that on a nonempty party set these are exactly Paper II's spectral points
  (`toOAIPoint`, `OAISpectralPoint.toSpectralPoint`, same values).
* `IsSegment γ x y` (`OAI/Geometry/HyperbolicGroups/Basic.lean:85-88`) is literally Paper II's
  `Geom.IsConstSpeedGeodesic γ x y`; `IsGeodesic`, `CATZero` (`:90-98`) → `OAIIsGeodesic`,
  `OAICATZero` below.

All OpenAI theorems used are restated for spaces in `Type` (OpenAI: `X : Type u` or `Type*`);
this is a special case of each.
-/

namespace CapsetPaper.OAIBridge

open Tensor NNReal

universe u

open Classical in
/-- OpenAI's `SiteTensor.Raw.diagonal I K α` (`SiteTensor/Raw.lean:70-71`): legs `α` at every site
and coefficient `∑ a : α, [x = fun _ => a]` (the common label). -/
noncomputable def rawDiagonal (I : Type) (K : Type u) [Field K] (α : Type) [Fintype α] :
    Tensor K I where
  idx _ := α
  coeff x := ∑ a : α, if x = (fun _ => a) then (1 : K) else 0

/-- OpenAI's `SpectralPlacementPrices K X` (`SpectralBooks/SpectralSpace.lean:48-63`), restated
with Paper II's tensors, for a metric space `X : Type`.  Field by field:
`price`, `zero_tensor`, `collapsed`, `group`, `wire`, `transport`, `dist_le_diagonal` are OpenAI's
fields verbatim under the dictionary above (OpenAI opens `Classical`; here the decidable-equality
instances used by `group` and by spectral points are explicit binders, which is equivalent since
`DecidableEq` is a subsingleton); in `normalized`, OpenAI's spectral point is an
`OAISpectralPoint` (see above). -/
structure OAISpp (K : Type u) [Field K] (X : Type) [MetricSpace X] where
  /-- the price of a tensor with finite leg type `I` placed at `x : I → X` -/
  price : {I : Type} → [Fintype I] → Tensor K I → (I → X) → ℝ
  /-- zero tensors have price `0` -/
  zero_tensor : ∀ {I : Type} [Fintype I] (T : Tensor K I), T.coeff = 0 → ∀ x : I → X,
    price T x = 0
  /-- all legs at one point give price `0` -/
  collapsed : ∀ {I : Type} [Fintype I] (T : Tensor K I) (p : X), price T (fun _ => p) = 0
  /-- grouping legs along `σ` -/
  group : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : Tensor K I) (σ : I → J) (x : J → X), price T (x ∘ σ) = price (T.group σ) x
  /-- the binary wire costs its length -/
  wire : ∀ x : Fin 2 → X, price (rawDiagonal (Fin 2) K (Fin 2)) x = dist (x 0) (x 1)
  /-- transport bound -/
  transport : ∀ {I : Type} [Fintype I] (T : Tensor K I) (x y : I → X),
    dist (price T x) (price T y) ≤ ∑ i, dist (x i) (y i) * Real.logb 2 (Fintype.card (T.idx i))
  /-- diameter bound -/
  dist_le_diagonal : ∀ {I : Type} [Fintype I] (x : I → X) (i j : I),
    dist (x i) (x j) ≤ price (rawDiagonal I K (Fin 2)) x
  /-- local form on injective placements of a nontrivial leg type -/
  normalized : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] (x : I ↪ X),
    ∃ φ : OAISpectralPoint K I, ∀ T : Tensor K I, T.coeff ≠ 0 →
      price T x = price (rawDiagonal I K (Fin 2)) x * Real.logb 2 (φ.toFun T : ℝ)

/-- OpenAI's `IsGeodesic X` (`OAI/Geometry/HyperbolicGroups/Basic.lean:90-91`): every two points
are joined by a constant-speed segment on `[0, 1]` (OpenAI's `IsSegment`, which is literally
Paper II's `Geom.IsConstSpeedGeodesic`). -/
def OAIIsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, Geom.IsConstSpeedGeodesic γ x y

/-- OpenAI's `CATZero X` (`OAI/Geometry/HyperbolicGroups/Basic.lean:94-98`): every two points are
joined by a constant-speed segment along which the CN inequality holds for every point `z` and
every `t ∈ [0, 1]`. -/
def OAICATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, Geom.IsConstSpeedGeodesic γ x y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2

/-- OpenAI's `SpectralPlacementPrices.catZero` (`SpectralBooks/Theorem.lean:47-51`):
`(P : SpectralPlacementPrices K X) (g : IsGeodesic X) : CATZero X`. -/
def OAI_catZero (K : Type u) [Field K] : Prop :=
  ∀ (X : Type) [MetricSpace X], OAISpp K X → OAIIsGeodesic X → OAICATZero X

/-- OpenAI's `SiteTensor.rawLogPrice_transport` (`SpectralBooks/RawPriceTransport.lean:103-105`),
with `rawLogPrice φ c X = c * logb 2 (φ.val (ofRaw X))` (`RawLogPrice.lean:27-28`) and
`rawWireDistance φ c s t = rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![s, t])`
(`RawPriceTransport.lean:26-27`) unfolded, `φ` an `OAISpectralPoint`.  OpenAI's section variables
(`:22-23`): `{I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K] (φ) (c : ℝ)`;
theorem binders `(hc : 0 ≤ c) (T) (x y)`. -/
def OAI_rawLogPrice_transport (K : Type u) [Field K] : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (φ : OAISpectralPoint K J) (c : ℝ), 0 ≤ c → ∀ (T : Tensor K I) (x y : I → J),
      |c * Real.logb 2 (φ.toFun (T.group x) : ℝ) - c * Real.logb 2 (φ.toFun (T.group y) : ℝ)| ≤
        ∑ i, c * Real.logb 2 (φ.toFun ((rawDiagonal (Fin 2) K (Fin 2)).group ![x i, y i]) : ℝ) *
          Real.logb 2 (Fintype.card (T.idx i))

/-- OpenAI's `SiteTensor.rawWireDistance_le_group_diagonal`
(`SpectralBooks/FinitePlacementDiameter.lean:62-65`), unfolded as above, `φ` an
`OAISpectralPoint`. -/
def OAI_rawWireDistance_le_group_diagonal (K : Type u) [Field K] : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (φ : OAISpectralPoint K J) (c : ℝ), 0 ≤ c → ∀ (x : I → J) (i j : I),
      c * Real.logb 2 (φ.toFun ((rawDiagonal (Fin 2) K (Fin 2)).group ![x i, x j]) : ℝ) ≤
        c * Real.logb 2 (φ.toFun ((rawDiagonal I K (Fin 2)).group x) : ℝ)

end CapsetPaper.OAIBridge
