module

public import CapsetPaper.Metric.CAT0

/-!
# The Fermat–Weber functional, the half-perimeter, flat-admissible weights

Paper, §3 and §4.1.  For three points `x = (x₁, x₂, x₃)` of a metric space `Y` and weights
`w ∈ ℝ³_{≥0}`:

* `fw w x p = ∑ᵢ wᵢ d(p, xᵢ)` (the paper's `f_w(p)`);
* `FW w x = inf_{p ∈ Y} f_w(p)` (the paper's `FW_w(x)`; Lean's `⨅` on `ℝ` is the infimum for
  families bounded below, which holds for `w ≥ 0`, the only case used);
* `IsWeightedFermatPoint w x p` — `p` minimizes `f_w` (a *weighted Fermat point* of `x`);
* `halfPerim x = ½ (|x₁x₂| + |x₂x₃| + |x₁x₃|)` (the paper's `W(x)`, "half the perimeter", for
  three points of a Euclidean space; the formula is stated for any metric space);
* `IsFlatAdmissible w` — every triangle in `ℝ²`, possibly degenerate, whose side lengths are at
  most `w₁, w₂, w₃` lies in a closed disk of radius `1/2`.  Labelled form: for every
  `z : Fin 3 → ℝ²` whose side opposite `zᵢ` has length `≤ wᵢ` there is `c` with all
  `|zᵢ c| ≤ 1/2`; quantifying over all labelled triangles covers every assignment of sides to
  weights.

Indices are `Fin 3 = {0, 1, 2}`; the paper's `x₁, x₂, x₃` are `x 0, x 1, x 2`, and its weights
`w = (w₁, w₂, w₃)` are `w 0, w 1, w 2`.
-/

@[expose] public section

namespace CapsetPaper.Geom

variable {Y : Type*} [MetricSpace Y]

/-- The weighted Fermat–Weber function `f_w(p) = ∑ᵢ wᵢ d(p, xᵢ)`. -/
noncomputable def fw (w : Fin 3 → ℝ) (x : Fin 3 → Y) (p : Y) : ℝ := ∑ i, w i * dist p (x i)

/-- The weighted Fermat–Weber value `FW_w(x) = inf_{p ∈ Y} f_w(p)`. -/
noncomputable def FW (w : Fin 3 → ℝ) (x : Fin 3 → Y) : ℝ := ⨅ p : Y, fw w x p

/-- `p` is a **weighted Fermat point** of `x`: a minimizer of `f_w` over `Y`. -/
def IsWeightedFermatPoint (w : Fin 3 → ℝ) (x : Fin 3 → Y) (p : Y) : Prop :=
  ∀ q : Y, fw w x p ≤ fw w x q

/-- The half-perimeter `W(x) = ½ (|x₁x₂| + |x₂x₃| + |x₁x₃|)`. -/
noncomputable def halfPerim (x : Fin 3 → Y) : ℝ :=
  (dist (x 0) (x 1) + dist (x 1) (x 2) + dist (x 0) (x 2)) / 2

/-- **Flat-admissible weights** (paper, §4.1): every triangle in `ℝ²`, possibly degenerate, whose
side lengths are at most `w₁, w₂, w₃` lies in a closed disk of radius `1/2`. -/
def IsFlatAdmissible (w : Fin 3 → ℝ) : Prop :=
  ∀ z : Fin 3 → E2, (∀ i : Fin 3, dist (z (i + 1)) (z (i + 2)) ≤ w i) →
    ∃ c : E2, ∀ i : Fin 3, dist (z i) c ≤ 1 / 2

end CapsetPaper.Geom

end
