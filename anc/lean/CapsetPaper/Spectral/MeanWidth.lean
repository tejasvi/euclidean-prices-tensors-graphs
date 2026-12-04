module

public import CapsetPaper.Metric.MeanWidth
public import CapsetPaper.Metric.FermatWeber

/-!
# Mean width of three points in the plane (classical statement)

The mean width is `CapsetPaper.Geom.meanWidth` ([E, §5.2]: `W(V) = √(2π) E s_V(G)`,
normalized so that a segment has mean width equal to its length), used in (H7) and (H9), and
`W(x)` is `CapsetPaper.Geom.halfPerim`.

* `MeanWidthThreePoints` — statement (classical, to be proved, not assumed): for three points of
  the plane the mean width is half the perimeter (the last sentences of (H7) and (H9): "which for
  three points is `W`", "For three points of a plane this is `W(V)`").
-/

@[expose] public section

namespace CapsetPaper

/-- Statement (classical; to be proved): for three points of the plane (degenerate triangles
included), the mean width of `{x₀, x₁, x₂}` is half the perimeter `W(x)`. -/
def MeanWidthThreePoints : Prop :=
  ∀ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
    Geom.meanWidth ({x 0, x 1, x 2} : Set (EuclideanSpace ℝ (Fin 2))) = Geom.halfPerim x

end CapsetPaper

end
