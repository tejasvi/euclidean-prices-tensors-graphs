module

public import CapsetPaper.Metric.Geodesic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic

/-!
# Flat convex subsets

(H9) and the proofs of Proposition 4.3 and Lemma 5.4 use convex subsets of a (CAT(0)) space that
are isometric to convex subsets of some `ℝ^m` with nonempty interior (planar sectors,
half-planes, flats).

* `IsFlatChart Q m e` — `Q` is a (geodesically) convex subset of `X` and `e : Q → ℝ^m` is an
  isometry of `Q` (with the induced metric) onto a convex subset of `ℝ^m` with nonempty
  interior.
* `IsFlatConvex Q` — such a chart exists for some `m`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set

variable {X : Type*} [MetricSpace X]

/-- `e` is a **flat chart** of `Q`: `Q` is convex in `X`, and `e` is an isometry from `Q` onto a
convex subset of `ℝ^m` with nonempty interior. -/
def IsFlatChart (Q : Set X) (m : ℕ) (e : Q → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsGeodConvex Q ∧ Isometry e ∧ Convex ℝ (range e) ∧ (interior (range e)).Nonempty

/-- `Q` is a **flat convex subset**: convex and isometric to a convex subset of some `ℝ^m` with
nonempty interior. -/
def IsFlatConvex (Q : Set X) : Prop :=
  ∃ (m : ℕ) (e : Q → EuclideanSpace ℝ (Fin m)), IsFlatChart Q m e

end CapsetPaper.Geom

end
