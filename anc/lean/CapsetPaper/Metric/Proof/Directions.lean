module

public import CapsetPaper.Metric.Proof.AngleTriangle
public import Mathlib.Topology.MetricSpace.Completion

/-!
# The completed space of directions exists

`directions_completion_exists_proof : directions_completion_exists` [BH, II.3.18]: if a nontrivial
geodesic issues from `y`, the nontrivial geodesics issuing from `y` with the Alexandrov angle form
a pseudometric space (`alexAngle_self`, `alexAngle_comm`, `alexAngle_triangle_proof`); its
completion (Mathlib's `UniformSpace.Completion`) with `dir c = [c]` (and `[c₀]` for
non-geodesics) is a model of `Σ̄_y Y`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

variable {Y : Type*} [MetricSpace Y]

/-- `∠(c, c) = 0` for a nontrivial geodesic `c`. -/
theorem alexAngle_self {c : ℝ → Y} {y : Y} (hc : IsGeodesicFrom c y) : alexAngle c c = 0 := by
  obtain ⟨hc0, a, ha, hca⟩ := hc
  unfold alexAngle
  have hev : (fun st : ℝ × ℝ => compAngle (c 0) (c st.1) (c st.2)) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
      fun _ => (0 : ℝ) := by
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ha) (Ioo_mem_nhdsGT ha)] with st hst
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hst
    have d1 : dist (c 0) (c st.1) = st.1 := by
      rw [hca 0 ⟨le_refl _, ha.le⟩ st.1 ⟨h1.le, h1'.le⟩, zero_sub, abs_neg, abs_of_pos h1]
    have d2 : dist (c 0) (c st.2) = st.2 := by
      rw [hca 0 ⟨le_refl _, ha.le⟩ st.2 ⟨h2.le, h2'.le⟩, zero_sub, abs_neg, abs_of_pos h2]
    have d12 : dist (c st.1) (c st.2) = |st.1 - st.2| := hca _ ⟨h1.le, h1'.le⟩ _ ⟨h2.le, h2'.le⟩
    show compAngle (c 0) (c st.1) (c st.2) = 0
    unfold compAngle
    rw [d1, d2, d12, sq_abs]
    rw [show (st.1 ^ 2 + st.2 ^ 2 - (st.1 - st.2) ^ 2) / (2 * st.1 * st.2) = 1 by
      field_simp; ring]
    exact Real.arccos_one
  rw [limsup_congr hev, limsup_const]

/-- `∠(c, c') = ∠(c', c)` for geodesics issuing from the same point. -/
theorem alexAngle_comm {c c' : ℝ → Y} (h0 : c 0 = c' 0) : alexAngle c c' = alexAngle c' c := by
  unfold alexAngle
  have e : (fun st : ℝ × ℝ => compAngle (c' 0) (c' st.1) (c st.2)) =
      (fun st : ℝ × ℝ => compAngle (c 0) (c st.1) (c' st.2)) ∘ Prod.swap := by
    funext st
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h0, compAngle_comm]
  rw [e]
  show limsSup (map _ _) = limsSup (map _ _)
  rw [← Filter.map_map, ← Filter.prod_comm]

/-- The nontrivial geodesics issuing from `y`. -/
def GeodFrom (Y : Type*) [MetricSpace Y] (y : Y) : Type _ := {c : ℝ → Y // IsGeodesicFrom c y}

/-- Constructor for `GeodFrom`. -/
def GeodFrom.mk {y : Y} (c : ℝ → Y) (h : IsGeodesicFrom c y) : GeodFrom Y y := ⟨c, h⟩

/-- The angle pseudometric on the geodesics issuing from `y`. -/
noncomputable instance GeodFrom.instPseudoMetricSpace (y : Y) : PseudoMetricSpace (GeodFrom Y y) where
  dist c c' := alexAngle c.1 c'.1
  dist_self c := alexAngle_self c.2
  dist_comm c c' := alexAngle_comm (c.2.1.trans c'.2.1.symm)
  dist_triangle c c' c'' := alexAngle_triangle_proof Y y c.1 c'.1 c''.1 c.2 c'.2 c''.2

/-- **The completed space of directions exists** [BH, II.3.18]. -/
theorem directions_completion_exists_proof : directions_completion_exists.{u} := by
  classical
  intro Y _ y ⟨c₀, hc₀⟩
  let dir : (ℝ → Y) → UniformSpace.Completion (GeodFrom Y y) := fun c =>
    if h : IsGeodesicFrom c y then ((GeodFrom.mk c h : GeodFrom Y y) : UniformSpace.Completion (GeodFrom Y y))
    else ((GeodFrom.mk c₀ hc₀ : GeodFrom Y y) : UniformSpace.Completion (GeodFrom Y y))
  refine ⟨UniformSpace.Completion (GeodFrom Y y), inferInstance, dir, inferInstance, ?_, ?_⟩
  · intro c c' hc hc'
    have e1 : dir c = ((GeodFrom.mk c hc : GeodFrom Y y) : UniformSpace.Completion (GeodFrom Y y)) :=
      dite_eq_left hc
    have e2 : dir c' = ((GeodFrom.mk c' hc' : GeodFrom Y y) : UniformSpace.Completion (GeodFrom Y y)) :=
      dite_eq_left hc'
    rw [e1, e2, UniformSpace.Completion.dist_eq]
    rfl
  · intro z ε hε
    obtain ⟨g, hg⟩ := (Metric.denseRange_iff.1 UniformSpace.Completion.denseRange_coe) z ε hε
    refine ⟨g.1, g.2, ?_⟩
    have e : dir g.1 = ((GeodFrom.mk g.1 g.2 : GeodFrom Y y) : UniformSpace.Completion (GeodFrom Y y)) :=
      dite_eq_left g.2
    rw [e, dist_comm]
    exact hg

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.directions_completion_exists_proof
