module

public import CapsetPaper.Metric.Proof.ConeCN

/-!
# The cone over a geodesic is a convex planar sector

`cone_sector_proof : cone_sector` (§2.4).  The distance formula is planar trigonometry.  For
convexity: the cone is CAT(0) (`cone_CAT0_of_CAT1`), hence uniquely geodesic, and between two
points of the sector the sector geodesic over a sub-geodesic of `c` (or the radial path) stays in
the sector (`cone_sector_geodesic`, `cone_radial_geodesic`).
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set

universe u v

variable {Z : Type*} [MetricSpace Z]

/-- A sub-geodesic of a geodesic path between two of its points. -/
theorem IsGeodesicPath.subGeod {c : ℝ → Z} {u u' : Z} (hc : IsGeodesicPath c u u') {φ φ' : ℝ}
    (hφ : φ ∈ Icc (0 : ℝ) (dist u u')) (hφ' : φ' ∈ Icc (0 : ℝ) (dist u u')) :
    ∃ σ : ℝ → Z, IsGeodesicPath σ (c φ) (c φ') ∧
      ∀ ψ ∈ Icc (0 : ℝ) (dist (c φ) (c φ')), ∃ φ'' ∈ Icc (0 : ℝ) (dist u u'), σ ψ = c φ'' := by
  have hd : dist (c φ) (c φ') = |φ - φ'| := hc.2.2 φ hφ φ' hφ'
  rcases le_total φ φ' with hle | hle
  · have hd' : dist (c φ) (c φ') = φ' - φ := by rw [hd, abs_sub_comm, abs_of_nonneg (by linarith)]
    refine ⟨fun x => c (φ + x), ⟨by simp, by rw [hd']; ring_nf, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [hd'] at ha hb
      rw [hc.2.2 _ ⟨by linarith [ha.1, hφ.1], by linarith [ha.2, hφ'.2]⟩ _
        ⟨by linarith [hb.1, hφ.1], by linarith [hb.2, hφ'.2]⟩]
      ring_nf
    · intro ψ hψ
      rw [hd'] at hψ
      exact ⟨φ + ψ, ⟨by linarith [hψ.1, hφ.1], by linarith [hψ.2, hφ'.2]⟩, rfl⟩
  · have hd' : dist (c φ) (c φ') = φ - φ' := by rw [hd, abs_of_nonneg (by linarith)]
    refine ⟨fun x => c (φ - x), ⟨by simp, by rw [hd']; ring_nf, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [hd'] at ha hb
      rw [hc.2.2 _ ⟨by linarith [ha.2, hφ'.1], by linarith [ha.1, hφ.2]⟩ _
        ⟨by linarith [hb.2, hφ'.1], by linarith [hb.1, hφ.2]⟩]
      rw [show φ - a - (φ - b) = -(a - b) by ring, abs_neg]
    · intro ψ hψ
      rw [hd'] at hψ
      exact ⟨φ - ψ, ⟨by linarith [hψ.2, hφ'.1], by linarith [hψ.1, hφ.2]⟩, rfl⟩

/-- In a uniquely geodesic space, a set containing a geodesic between any two of its points is
convex. -/
theorem isGeodConvex_of_geodesics {X : Type*} [MetricSpace X] (hU : IsUniquelyGeodesic X)
    {S : Set X} (h : ∀ p ∈ S, ∀ q ∈ S, ∃ g : ℝ → X, IsGeodesicPath g p q ∧ geodImage g p q ⊆ S) :
    IsGeodConvex S := by
  intro p hp q hq
  obtain ⟨g, hg, hgS⟩ := h p hp q hq
  refine ⟨⟨g, hg⟩, fun g' hg' => ?_⟩
  rintro z ⟨τ, hτ, rfl⟩
  rw [← hU.2 p q g g' hg hg' hτ]
  exact hgS ⟨τ, hτ, rfl⟩

/-- **The cone over a geodesic of length `< π` is a convex planar sector** (§2.4). -/
theorem cone_sector_proof : cone_sector.{u, v} := by
  intro Z _ K _ ι hZ1 hZ hι u u' c hc hlt
  have hK : IsCAT0 K := cone_CAT0_of_CAT1 hZ1 hZ hι
  have hU : IsUniquelyGeodesic K := cat0_uniquelyGeodesic K hK
  refine ⟨?_, ?_⟩
  · intro t t' φ φ' ht ht' hφ hφ'
    rw [hι.1 t t' _ _ ht ht', coneDist, hc.2.2 φ hφ φ' hφ', Real.cos_abs]
    congr 1
    rw [Real.cos_sub]
    linear_combination (-t ^ 2) * Real.sin_sq_add_cos_sq φ + (-t' ^ 2) * Real.sin_sq_add_cos_sq φ'
  · apply isGeodConvex_of_geodesics hU
    rintro p ⟨t, ht, φ, hφ, rfl⟩ q ⟨t', ht', φ', hφ', rfl⟩
    by_cases hcase : t = 0 ∨ t' = 0
    · obtain ⟨g, hg, himg⟩ := cone_radial_geodesic hι.1 ht ht' (Or.inr hcase)
      refine ⟨g, hg, ?_⟩
      rintro z ⟨τ, -, rfl⟩
      rcases himg τ with ⟨ρ, hρ, h⟩ | ⟨ρ, hρ, h⟩
      · exact ⟨ρ, hρ, φ, hφ, h.symm⟩
      · exact ⟨ρ, hρ, φ', hφ', h.symm⟩
    · push Not at hcase
      obtain ⟨σ, hσ, hσimg⟩ := hc.subGeod hφ hφ'
      have hlt' : dist (c φ) (c φ') < Real.pi := by
        rw [hc.2.2 φ hφ φ' hφ']
        have : |φ - φ'| ≤ dist u u' :=
          abs_le.2 ⟨by linarith [hφ.1, hφ'.2], by linarith [hφ.2, hφ'.1]⟩
        linarith
      obtain ⟨g, hg, himg⟩ := cone_sector_geodesic hι.1 (lt_of_le_of_ne ht (Ne.symm hcase.1))
        (lt_of_le_of_ne ht' (Ne.symm hcase.2)) hlt' hσ
      refine ⟨g, hg, ?_⟩
      rintro z ⟨τ, hτ, rfl⟩
      obtain ⟨ρ, hρ, ψ, hψ, h⟩ := himg τ hτ
      obtain ⟨φ'', hφ'', hσψ⟩ := hσimg ψ hψ
      exact ⟨ρ, hρ, φ'', hφ'', by rw [h, hσψ]⟩

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cone_sector_proof
