module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mean width

Following [E, §5.2] (cited in (H7) and (H9)): for a nonempty bounded set `V ⊂ ℝ^m` with support
function `s_V(u) = sup_{x ∈ V} ⟪u, x⟫`, the **mean width** is
`W(V) = √(2π) · E s_V(G)`, `G ∼ N(0, I_m)`
(`ProbabilityTheory.stdGaussian`).  This is the average over directions of the width
`s_V(u) + s_V(-u)`, normalized so that a segment has mean width equal to its length
(`√(2π) E (G₁)⁺ = 1`); it does not change under translations, rotations and isometric embedding
into a higher-dimensional Euclidean space, a singleton has mean width `0`, and for three points
of a plane it is half the perimeter `W` [E, §5.2].

Only finite nonempty `V` are used (in (H7), (H9)).  For `m = 0` the definition gives `0`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- The support function `s_V(u) = sup_{x ∈ V} ⟪u, x⟫` of `V ⊆ ℝ^m`. -/
noncomputable def supportFun {m : ℕ} (V : Set (EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⨆ x : V, ⟪u, (x : EuclideanSpace ℝ (Fin m))⟫

/-- The **mean width** `W(V) = √(2π) · E s_V(G)`, `G` standard Gaussian on `ℝ^m` [E, §5.2],
normalized so that a segment has mean width equal to its length. -/
noncomputable def meanWidth {m : ℕ} (V : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, supportFun V u ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))

end CapsetPaper.Geom

end
